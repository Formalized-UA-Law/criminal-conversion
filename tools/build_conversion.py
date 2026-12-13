#!/usr/bin/env python3
"""Tie the conversion kernel to lines of article 72 of the Criminal Code.

Part one of article 72 writes how many days or hours of a milder punishment
answer one day of a stricter one. Each point opens with
``одному дню <stricter> відповідають`` and lists the milder kinds, on the same
line or on the lettered lines below it. Part seven writes one more ratio, for
round-the-clock house arrest.

Article 51 lists the kinds of punishment. The position of each kind in that
list is stored next to the ratios.

Only these wordings are read. A count, a unit or a kind that is not in the
tables below stops the build. ``день за день`` in part five has no numeral and
is not read.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "19efb0127dc0829e390e164e9a661e62ed630a57"
SOURCE_SHA256 = "eb134ee0ddcfbbf2c7dc6dbfc50c2d7ab06377df36506bbe954c23a2fa3d8d61"
NREG = "2341-14"
EDITION_DATE = "2026-11-28"
EXPECTED_ARTICLES = 566
LIST_ARTICLE = (51,)
RATIO_ARTICLE = (72,)
JOIN_ARTICLE = (71,)
# Part two of article 71: the two ceilings of joined imprisonment, in years.
CEILINGS = {
    "не повинен перевищувати п'ятнадцяти років": ("ordinary", 15),
    "не повинен перевищувати двадцяти п'яти років": ("especiallyGrave", 25),
}

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
SECTION_RE = re.compile(r"^#{1,5}\s+\S")
PART_RE = re.compile(r"^(\d+)\\\.\s")
POINT_RE = re.compile(r"^(\d+(?:-\d+)?)\)\s+(.*)$")
LETTER_RE = re.compile(r"^([а-яіїєґ](?:-\d+)?)\)\s+(.*)$")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")

KINDS = [
    "imprisonment",
    "battalion",
    "arrest",
    "restriction",
    "probation",
    "serviceRestriction",
    "correctional",
    "community",
]
# Genitive, as article 72 writes the kinds after a count.
GENITIVE = {
    "позбавлення волі": "imprisonment",
    "тримання в дисциплінарному батальйоні військовослужбовців": "battalion",
    "арешту": "arrest",
    "обмеження волі": "restriction",
    "пробаційного нагляду": "probation",
    "службового обмеження для військовослужбовців": "serviceRestriction",
    "виправних робіт": "correctional",
    "громадських робіт": "community",
}
# Nominative, as article 51 lists them.
NOMINATIVE = {
    "позбавлення волі на певний строк": "imprisonment",
    "тримання в дисциплінарному батальйоні військовослужбовців": "battalion",
    "арешт": "arrest",
    "обмеження волі": "restriction",
    "пробаційний нагляд": "probation",
    "службові обмеження для військовослужбовців": "serviceRestriction",
    "виправні роботи": "correctional",
    "громадські роботи": "community",
}
COUNTS = {"один": 1, "одному": 1, "два": 2, "три": 3, "вісім": 8}
UNITS = {"день": "day", "дні": "day", "дню": "day", "годин": "hour"}
OPENING = "одному дню "
VERBS = (" відповідають", " відповідає")
HOUSE_ARREST = "цілодобового домашнього арешту"


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def soften(line: str) -> str:
    text = (
        line.replace("’", "'")
        .replace("‘", "'")
        .replace("ʼ", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ'\-\s]", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def kinds_of(phrase: str, table: dict[str, str]) -> list[str]:
    """Kinds named by ``phrase``, whose alternatives are joined by ``або``."""
    found = []
    for piece in phrase.split(" або "):
        piece = piece.strip()
        if piece not in table:
            raise ParseError(f"kind: {piece!r}")
        found.append(table[piece])
    return found


def amounts_of(item: str) -> list[dict]:
    """``<count> <unit> <kind> [або [<count> <unit>] <kind>]`` as lower sides."""
    found = []
    count = unit = None
    for piece in item.split(" або "):
        words = piece.strip().split()
        if words and words[0] in COUNTS:
            if len(words) < 3 or words[1] not in UNITS:
                raise ParseError(f"amount: {piece!r}")
            count, unit = COUNTS[words[0]], UNITS[words[1]]
            words = words[2:]
        if count is None:
            raise ParseError(f"no count: {piece!r}")
        kind = " ".join(words)
        if kind not in GENITIVE:
            raise ParseError(f"kind: {kind!r}")
        found.append({"lower": GENITIVE[kind], "amount": count, "unit": unit, "phrase": piece.strip()})
    return found


def opening_of(text: str) -> tuple[list[str], str] | None:
    """Upper kinds and the rest of a line that opens a point of part one."""
    if not text.startswith(OPENING):
        return None
    for verb in VERBS:
        at = text.find(verb)
        if at >= 0:
            uppers = kinds_of(text[len(OPENING) : at], GENITIVE)
            return uppers, text[at + len(verb) :].strip()
    raise ParseError(f"no verb: {text!r}")


def walk(lines: list[str]) -> dict:
    rules: list[dict] = []
    ceilings: list[dict] = []
    order: list[dict] = []
    credits: list[dict] = []
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    key: tuple[int, ...] | None = None
    ordinal = 0
    excluded = False
    part = 0
    point = 0
    uppers: list[str] = []
    position = 0
    for line_no, line in enumerate(lines, 1):
        if line.lstrip().startswith(">"):
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            ordinal = seen[key]
            excluded = "виключено" in heading.group(2).lower()
            part = point = position = 0
            uppers = []
            continue
        if SECTION_RE.match(line):
            key = None
            continue
        if key not in (LIST_ARTICLE, RATIO_ARTICLE, JOIN_ARTICLE) or ordinal != 1:
            continue
        if not line.strip() or line.startswith("<a "):
            continue
        base = {"code": code_of(key), "headingOrdinal": ordinal, "line": line_no, "excluded": excluded}
        if key == JOIN_ARTICLE:
            started = PART_RE.match(line)
            soft = soften(line)
            for phrase, (name, years) in CEILINGS.items():
                if soft.count(phrase) > 1 or (phrase in soft and not started):
                    raise ParseError(f"line {line_no}: ceiling {phrase!r}")
                if phrase in soft:
                    ceilings.append(
                        {**base, "part": int(started.group(1)), "case": name, "years": years, "phrase": phrase}
                    )
            continue
        numbered = POINT_RE.match(line)
        if key == LIST_ARTICLE:
            if not numbered:
                continue
            position += 1
            name = soften(numbered.group(2))
            order.append(
                {**base, "label": numbered.group(1), "position": position, "kind": NOMINATIVE.get(name), "phrase": name}
            )
            continue
        started = PART_RE.match(line)
        if started:
            part = int(started.group(1))
            point = 0
            uppers = []
            soft = soften(line)
            if HOUSE_ARREST in soft:
                at = soft.index(HOUSE_ARREST)
                before = soft[:at].split()[-2:]
                after = soft[at + len(HOUSE_ARREST) :].strip()
                if len(before) != 2 or before[0] not in COUNTS or before[1] not in UNITS:
                    raise ParseError(f"line {line_no}: house arrest amount")
                opened = opening_of(after.removeprefix("відповідають ").strip() + " відповідають")
                if opened is None or opened[0] != ["imprisonment"]:
                    raise ParseError(f"line {line_no}: house arrest target")
                credits.append(
                    {**base, "part": part, "amount": COUNTS[before[0]], "unit": UNITS[before[1]], "upper": "imprisonment"}
                )
            continue
        if part != 1:
            continue
        try:
            if numbered:
                point = int(numbered.group(1))
                opened = opening_of(soften(numbered.group(2)))
                if opened is None:
                    raise ParseError("point does not open a ratio")
                uppers, rest = opened
                items = [rest] if rest else []
            else:
                lettered = LETTER_RE.match(line)
                if not lettered or not uppers:
                    raise ParseError("line outside a ratio")
                items = [soften(lettered.group(2))]
            for item in items:
                for lower in amounts_of(item):
                    for upper in uppers:
                        rules.append({**base, "part": part, "point": point, "upper": upper, **lower})
        except ParseError as exc:
            raise ParseError(f"line {line_no}: {exc}") from exc
    if headings != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {headings} != {EXPECTED_ARTICLES}")
    for index, rule in enumerate(rules, 1):
        rule["index"] = index
    return {"rules": rules, "order": order, "credits": credits, "ceilings": ceilings, "headings": headings}


def rate(rules: list[dict], upper: str, lower: str) -> int | None:
    found = [rule["amount"] for rule in rules if rule["upper"] == upper and rule["lower"] == lower]
    if len(found) > 1:
        raise ParseError(f"two ratios for {upper} and {lower}")
    return found[0] if found else None


def broken_triangles(rules: list[dict]) -> list[dict]:
    found = []
    for a in KINDS:
        for b in KINDS:
            for c in KINDS:
                x, y, z = rate(rules, a, b), rate(rules, b, c), rate(rules, a, c)
                if x is not None and y is not None and z is not None and x * y != z:
                    found.append({"upper": a, "middle": b, "lower": c, "via": x * y, "direct": z})
    return found


def missing_pairs(rules: list[dict]) -> list[list[str]]:
    found = []
    for i, a in enumerate(KINDS):
        for b in KINDS[i + 1 :]:
            if rate(rules, a, b) is None and rate(rules, b, a) is None:
                found.append([a, b])
    return found


def against_list_order(rules: list[dict], order: list[dict]) -> list[list]:
    position = {item["kind"]: item["position"] for item in order if item["kind"]}
    return [
        [rule["upper"], rule["lower"], rule["line"]]
        for rule in rules
        if position[rule["upper"]] < position[rule["lower"]]
    ]


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"], check=True, capture_output=True, text=True
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_against_skeleton(data: dict, skeleton: Path) -> None:
    saved = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in saved["acts"] if item["slug"] == NREG)
    if act["lean"] != "criminal" or len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton criminal code changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    for record in data["rules"] + data["order"] + data["credits"] + data["ceilings"]:
        group = groups.get(record["code"])
        if not group or record["headingOrdinal"] != 1 or len(group) != 1:
            raise ParseError(f"line {record['line']}: code {record['code']} is not one criminal-code article")
        if group[0]["excluded"] != record["excluded"] or record["excluded"]:
            raise ParseError(f"line {record['line']}: excluded article")


# (line, point, upper, lower, amount, unit)
EXPECTED_RULES = [
    (1764, 1, "imprisonment", "battalion", 1, "day"),
    (1764, 1, "imprisonment", "arrest", 1, "day"),
    (1767, 1, "imprisonment", "probation", 2, "day"),
    (1770, 1, "imprisonment", "restriction", 2, "day"),
    (1773, 1, "imprisonment", "serviceRestriction", 3, "day"),
    (1773, 1, "imprisonment", "correctional", 3, "day"),
    (1776, 1, "imprisonment", "community", 8, "hour"),
    (1782, 2, "battalion", "restriction", 2, "day"),
    (1782, 2, "arrest", "restriction", 2, "day"),
    (1785, 2, "battalion", "serviceRestriction", 3, "day"),
    (1785, 2, "arrest", "serviceRestriction", 3, "day"),
    (1785, 2, "battalion", "correctional", 3, "day"),
    (1785, 2, "arrest", "correctional", 3, "day"),
    (1788, 2, "battalion", "probation", 2, "day"),
    (1788, 2, "arrest", "probation", 2, "day"),
    (1791, 3, "restriction", "serviceRestriction", 3, "day"),
    (1791, 3, "restriction", "correctional", 3, "day"),
    (1794, 4, "restriction", "community", 8, "hour"),
    (1794, 4, "arrest", "community", 8, "hour"),
    (1797, 5, "restriction", "probation", 1, "day"),
]
EXPECTED_ORDER = [
    ("громадські роботи", "community", 5),
    ("виправні роботи", "correctional", 6),
    ("службові обмеження для військовослужбовців", "serviceRestriction", 7),
    ("пробаційний нагляд", "probation", 9),
    ("арешт", "arrest", 10),
    ("обмеження волі", "restriction", 11),
    ("тримання в дисциплінарному батальйоні військовослужбовців", "battalion", 12),
    ("позбавлення волі на певний строк", "imprisonment", 13),
]
EXPECTED_LIST_LENGTH = 14
EXPECTED_CREDITS = [(1815, 7, 3, "day", "imprisonment")]
EXPECTED_CEILINGS = [(1740, 2, "ordinary", 15), (1740, 2, "especiallyGrave", 25)]
EXPECTED_BROKEN = [
    ("imprisonment", "restriction", "serviceRestriction", 6, 3),
    ("imprisonment", "restriction", "correctional", 6, 3),
    ("imprisonment", "restriction", "community", 16, 8),
    ("battalion", "restriction", "serviceRestriction", 6, 3),
    ("battalion", "restriction", "correctional", 6, 3),
    ("arrest", "restriction", "serviceRestriction", 6, 3),
    ("arrest", "restriction", "correctional", 6, 3),
    ("arrest", "restriction", "community", 16, 8),
]
EXPECTED_MISSING = [
    ["battalion", "arrest"],
    ["battalion", "community"],
    ["probation", "serviceRestriction"],
    ["probation", "correctional"],
    ["probation", "community"],
    ["serviceRestriction", "correctional"],
    ["serviceRestriction", "community"],
    ["correctional", "community"],
]
EXPECTED_AGAINST = [["arrest", "restriction", 1782]]


def check_corpus(data: dict) -> None:
    got = [(r["line"], r["point"], r["upper"], r["lower"], r["amount"], r["unit"]) for r in data["rules"]]
    if got != EXPECTED_RULES:
        raise ParseError(f"rules {got}")
    named = [(o["phrase"], o["kind"], o["position"]) for o in data["order"] if o["kind"]]
    if named != EXPECTED_ORDER or len(data["order"]) != EXPECTED_LIST_LENGTH:
        raise ParseError(f"order {named} of {len(data['order'])}")
    credits = [(c["line"], c["part"], c["amount"], c["unit"], c["upper"]) for c in data["credits"]]
    if credits != EXPECTED_CREDITS:
        raise ParseError(f"credits {credits}")
    ceilings = [(c["line"], c["part"], c["case"], c["years"]) for c in data["ceilings"]]
    if ceilings != EXPECTED_CEILINGS:
        raise ParseError(f"ceilings {ceilings}")
    broken = [(b["upper"], b["middle"], b["lower"], b["via"], b["direct"]) for b in data["brokenTriangles"]]
    if broken != EXPECTED_BROKEN:
        raise ParseError(f"broken triangles {broken}")
    if data["missingPairs"] != EXPECTED_MISSING:
        raise ParseError(f"missing pairs {data['missingPairs']}")
    if data["againstListOrder"] != EXPECTED_AGAINST:
        raise ParseError(f"against list order {data['againstListOrder']}")


def self_test() -> None:
    opened = opening_of(soften("одному дню обмеження волі або арешту відповідають вісім годин громадських робіт;"))
    if opened != (["restriction", "arrest"], "вісім годин громадських робіт"):
        raise ParseError(f"opening {opened}")
    both = amounts_of(soften("три дні службового обмеження для військовослужбовців або три дні виправних робіт;"))
    if [(x["lower"], x["amount"], x["unit"]) for x in both] != [
        ("serviceRestriction", 3, "day"),
        ("correctional", 3, "day"),
    ]:
        raise ParseError(f"amounts {both}")
    shared = amounts_of(soften("один день тримання в дисциплінарному батальйоні військовослужбовців або арешту;"))
    if [(x["lower"], x["amount"]) for x in shared] != [("battalion", 1), ("arrest", 1)]:
        raise ParseError(f"shared count {shared}")
    for bad in ("п'ять днів арешту", "два тижні арешту", "два дні штрафу"):
        try:
            amounts_of(soften(bad))
        except ParseError:
            continue
        raise ParseError(f"accepted {bad!r}")


def lean_rule(rule: dict) -> str:
    return (
        f"{{ point := {rule['point']}, index := {rule['index']}, line := {rule['line']}, "
        f"upper := Kind.{rule['upper']}, lower := Kind.{rule['lower']}, "
        f"amount := {rule['amount']}, unit := TimeUnit.{rule['unit']} }}"
    )


def find_rule(data: dict, upper: str, lower: str) -> dict:
    return next(r for r in data["rules"] if r["upper"] == upper and r["lower"] == lower)


def emit_lean(data: dict) -> str:
    rules = data["rules"]
    named = [item for item in data["order"] if item["kind"]]
    credit = data["credits"][0]
    broken = ", ".join(
        f"(Kind.{b['upper']}, Kind.{b['middle']}, Kind.{b['lower']}, {b['via']}, {b['direct']})"
        for b in data["brokenTriangles"]
    )
    missing = ", ".join(f"(Kind.{a}, Kind.{b})" for a, b in data["missingPairs"])
    against = ", ".join(f"(Kind.{a}, Kind.{b}, {line})" for a, b, line in data["againstListOrder"])
    first = find_rule(data, "imprisonment", "restriction")
    second = find_rule(data, "restriction", "serviceRestriction")
    third = find_rule(data, "imprisonment", "serviceRestriction")
    a = first["amount"]
    b = find_rule(data, "restriction", "correctional")["amount"]
    d = find_rule(data, "imprisonment", "correctional")["amount"]
    hours_b = find_rule(data, "restriction", "community")["amount"]
    hours_d = find_rule(data, "imprisonment", "community")["amount"]
    ceiling = {item["case"]: item["years"] for item in data["ceilings"]}
    lines = [
        "import CriminalConversion.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace CriminalConversion.Generated",
        "",
        "open CriminalConversion",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
        "/-- Part one of article 72: one day of `upper` answers `amount` units of `lower`. -/",
        "def rules : List Rule := [",
        *[f"  {lean_rule(rule)}," for rule in rules],
        "]",
        "",
        "/-- The position of each kind in the list of article 51. -/",
        "def listOrder : List ListEntry := [",
        *[
            f"  {{ kind := Kind.{item['kind']}, position := {item['position']}, line := {item['line']} }},"
            for item in named
        ],
        "]",
        "",
        "/-- Part seven of article 72: so many days of round-the-clock house arrest",
        "answer one day of imprisonment. -/",
        f"def houseArrestDays : Nat := {credit['amount']}",
        "",
        "theorem rules_ok : rulesOk rules = true := by decide",
        f"theorem rule_count : rules.length = {len(rules)} := rfl",
        f"theorem list_order_count : listOrder.length = {len(named)} := rfl",
        "",
        "/-- No pair of kinds has two ratios. -/",
        "theorem one_ratio_per_pair : pairsDistinct rules = true := by decide",
        "",
        "/-- Community works are counted in hours and every other kind in days. -/",
        "theorem hours_only_for_community :",
        "    rules.all (fun r => (r.unit == TimeUnit.hour) == (r.lower == Kind.community)) = true := by",
        "  decide",
        "",
        "/-- Every kind of part one has a position in the list of article 51. -/",
        "theorem every_kind_is_listed :",
        "    allKinds.all (fun k => (positionOf listOrder k).isSome) = true := by decide",
        "",
        "/-- The triangles of ratios that do not multiply: going through the middle kind",
        "gives `via`, the direct ratio gives `direct`. -/",
        "theorem broken_triangles :",
        f"    brokenTriangles rules = [{broken}] := by decide",
        "",
        "/-- Every broken triangle goes through restriction of liberty, and the way",
        "through it is exactly twice the direct ratio. -/",
        "theorem every_break_is_through_restriction :",
        "    (brokenTriangles rules).all (fun t =>",
        "      (t.2.1 == Kind.restriction) && decide (t.2.2.2.1 = 2 * t.2.2.2.2)) = true := by decide",
        "",
        "/-- The pairs of kinds for which part one writes no ratio in either direction. -/",
        "theorem missing_pairs :",
        f"    missingPairs rules = [{missing}] := by decide",
        "",
        "/-- The ratios whose stricter side stands earlier in the list of article 51",
        "than their milder side. -/",
        "theorem against_list_order :",
        f"    againstListOrder rules listOrder = [{against}] := by decide",
        "",
        "/-- The three ratios of one broken triangle, as stored. -/",
        "theorem triangle_ratios :",
        f"    rate rules Kind.imprisonment Kind.restriction = some {first['amount']} ∧",
        f"      rate rules Kind.restriction Kind.serviceRestriction = some {second['amount']} ∧",
        f"      rate rules Kind.imprisonment Kind.serviceRestriction = some {third['amount']} := by decide",
        "",
        "/-- No weights of the kinds agree with every ratio of part one. A weight is",
        "how much one day (or hour) of a kind counts; positive rational weights can be",
        "scaled to natural numbers, so natural numbers lose nothing. -/",
        "theorem no_consistent_weights (w : Kind → Nat) (hpos : 0 < w Kind.serviceRestriction)",
        "    (h : ∀ r, r ∈ rules → w r.upper = r.amount * w r.lower) : False := by",
        f"  have h1 := h {lean_rule(first)} (by simp [rules])",
        f"  have h2 := h {lean_rule(second)} (by simp [rules])",
        f"  have h3 := h {lean_rule(third)} (by simp [rules])",
        "  simp only at h1 h2 h3",
        "  omega",
        "",
        "/-- Part two of article 71: joined imprisonment must not exceed so many years. -/",
        f"def ordinaryCeiling : Nat := {ceiling['ordinary']}",
        "",
        "/-- The same where one of the offences is an especially grave crime. -/",
        f"def especiallyGraveCeiling : Nat := {ceiling['especiallyGrave']}",
        "",
        "theorem ceilings_are_ordered : ordinaryCeiling < especiallyGraveCeiling := by decide",
        "",
        "/-- The ratios used below, as stored: imprisonment to restriction of liberty,",
        "restriction of liberty to correctional works, imprisonment to correctional works,",
        "and the two ratios to hours of community works. -/",
        "theorem joining_ratios :",
        f"    rate rules Kind.imprisonment Kind.restriction = some {a} ∧",
        f"      rate rules Kind.restriction Kind.correctional = some {b} ∧",
        f"      rate rules Kind.imprisonment Kind.correctional = some {d} ∧",
        f"      rate rules Kind.restriction Kind.community = some {hours_b} ∧",
        f"      rate rules Kind.imprisonment Kind.community = some {hours_d} := by decide",
        "",
        "/-- With the stored ratios, for every term of imprisonment, of restriction of",
        "liberty and of correctional works: joining in two steps, through restriction of",
        "liberty, counts less imprisonment than joining all three at once. Both sides",
        "are in the same scaled unit. -/",
        "theorem staged_joining_counts_less (i r c : Nat) (hc : 0 < c) :",
        f"    stagedScaled {a} {b} {d} i r c < directScaled {a} {b} {d} i r c :=",
        "  staged_is_less_when_ratios_break _ _ _ i r c (by decide) hc",
        "",
        "/-- The difference is one sixth of the correctional term: three parts of the",
        "eighteen that make one unit of imprisonment on this scale. -/",
        "theorem staged_joining_loses_a_sixth (i r c : Nat) :",
        f"    directScaled {a} {b} {d} i r c = stagedScaled {a} {b} {d} i r c + 3 * c ∧",
        f"      {a} * {b} * {d} = 18 := by",
        "  refine ⟨?_, by decide⟩",
        "  simp only [directScaled, stagedScaled]",
        "  omega",
        "",
        "/-- The same for hours of community works. -/",
        "theorem staged_joining_counts_fewer_hours (i r g : Nat) (hg : 0 < g) :",
        f"    stagedScaled {a} {hours_b} {hours_d} i r g < directScaled {a} {hours_b} {hours_d} i r g :=",
        "  staged_is_less_when_ratios_break _ _ _ i r g (by decide) hg",
        "",
        "end CriminalConversion.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if sha256(act / "source.htm") != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("Criminal Code source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("Criminal Code meta.json does not match the pin")
    text_path = act / "text.md"
    parsed = walk(text_path.read_text(encoding="utf-8").splitlines())
    data = {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "articleCount": parsed["headings"],
        "kinds": KINDS,
        "rules": parsed["rules"],
        "order": parsed["order"],
        "credits": parsed["credits"],
        "ceilings": parsed["ceilings"],
    }
    data["brokenTriangles"] = broken_triangles(data["rules"])
    data["missingPairs"] = missing_pairs(data["rules"])
    data["againstListOrder"] = against_list_order(data["rules"], data["order"])
    data["counts"] = {
        "rule": len(data["rules"]),
        "listed": len(data["order"]),
        "credit": len(data["credits"]),
        "ceiling": len(data["ceilings"]),
        "broken": len(data["brokenTriangles"]),
        "missing": len(data["missingPairs"]),
    }
    check_against_skeleton(data, skeleton)
    check_corpus(data)
    return data


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "conversion.json"
    lean_path = ROOT / "CriminalConversion" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    print(data["counts"])
    for rule in data["rules"]:
        print(f"L{rule['line']} p{rule['point']} {rule['upper']} -> {rule['amount']} {rule['unit']} {rule['lower']}")
    print("ceilings", [(c["line"], c["case"], c["years"]) for c in data["ceilings"]])
    print("broken", [(b["upper"], b["middle"], b["lower"], b["via"], b["direct"]) for b in data["brokenTriangles"]])
    print("missing", data["missingPairs"])
    print("against", data["againstListOrder"])


if __name__ == "__main__":
    main()
