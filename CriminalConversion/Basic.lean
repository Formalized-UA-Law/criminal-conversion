/-
Ratios between kinds of punishment, article 72 of the Criminal Code.

Part one writes how many days, or hours, of a milder punishment answer one
day of a stricter one. Each written ratio is one `Rule`. The kernel never
derives a ratio the text does not write, and it never divides: an amount of
the stricter kind is turned into the milder kind by multiplication.

The ratios form a table, and a table can be checked for agreement with
itself. Where going through a middle kind gives another number than the
direct ratio, a theorem says so for every number of days. Which way a court
must go, and what follows for a sentence, is decided outside this kernel.
-/
namespace CriminalConversion

inductive Kind
  | imprisonment
  | battalion
  | arrest
  | restriction
  | probation
  | serviceRestriction
  | correctional
  | community
deriving Repr, DecidableEq, BEq, Inhabited

/-- The kinds of part one, in the order of the enumeration. -/
def allKinds : List Kind :=
  [Kind.imprisonment, Kind.battalion, Kind.arrest, Kind.restriction, Kind.probation,
    Kind.serviceRestriction, Kind.correctional, Kind.community]

inductive TimeUnit
  | day
  | hour
deriving Repr, DecidableEq, BEq, Inhabited

/-- One day of `upper` answers `amount` units of `lower`. -/
structure Rule where
  point : Nat
  index : Nat
  line : Nat
  upper : Kind
  lower : Kind
  amount : Nat
  unit : TimeUnit
deriving Repr, DecidableEq, BEq

/-- One kind in the list of article 51. -/
structure ListEntry where
  kind : Kind
  position : Nat
  line : Nat
deriving Repr, DecidableEq, BEq

def rulesOk (xs : List Rule) : Bool :=
  xs.all fun r =>
    decide (0 < r.amount) && decide (0 < r.point) && decide (0 < r.index) &&
      decide (0 < r.line) && (r.upper != r.lower)

/-- No two rules name the same stricter and milder kind. -/
def pairsDistinct : List Rule → Bool
  | [] => true
  | r :: rest =>
      rest.all (fun s => !((s.upper == r.upper) && (s.lower == r.lower))) && pairsDistinct rest

/-- The written ratio between two kinds, if part one writes one. -/
def rate (xs : List Rule) (upper lower : Kind) : Option Nat :=
  (xs.find? fun r => (r.upper == upper) && (r.lower == lower)).map (·.amount)

def positionOf (order : List ListEntry) (k : Kind) : Option Nat :=
  (order.find? fun e => e.kind == k).map (·.position)

/-- Triples of kinds whose three ratios are all written and do not multiply.
Each entry carries the product through the middle kind and the direct ratio. -/
def brokenTriangles (xs : List Rule) : List (Kind × Kind × Kind × Nat × Nat) :=
  allKinds.flatMap fun a =>
    allKinds.flatMap fun b =>
      allKinds.filterMap fun c =>
        match rate xs a b, rate xs b c, rate xs a c with
        | some x, some y, some z => if x * y = z then none else some (a, b, c, x * y, z)
        | _, _, _ => none

/-- Later kinds of the list `ks` paired with `a`. -/
def pairsAfter (xs : List Rule) (a : Kind) (ks : List Kind) : List (Kind × Kind) :=
  (ks.filter fun b => (rate xs a b).isNone && (rate xs b a).isNone).map fun b => (a, b)

def missingFrom (xs : List Rule) : List Kind → List (Kind × Kind)
  | [] => []
  | a :: rest => pairsAfter xs a rest ++ missingFrom xs rest

/-- Pairs of kinds with no written ratio in either direction. -/
def missingPairs (xs : List Rule) : List (Kind × Kind) :=
  missingFrom xs allKinds

/-- Rules whose stricter kind stands earlier in the list of article 51 than
their milder kind. -/
def againstListOrder (xs : List Rule) (order : List ListEntry) : List (Kind × Kind × Nat) :=
  xs.filterMap fun r =>
    match positionOf order r.upper, positionOf order r.lower with
    | some p, some q => if p < q then some (r.upper, r.lower, r.line) else none
    | _, _ => none

/-- `days` of the stricter kind, in units of the milder kind, at ratio `x`. -/
def expand (x days : Nat) : Nat :=
  x * days

/-- For every number of days: where the ratios through a middle kind do not
multiply to the direct ratio, the two ways give different amounts of the
milder kind. -/
theorem paths_differ (x y z days : Nat) (h : x * y ≠ z) (hd : 0 < days) :
    expand y (expand x days) ≠ expand z days := by
  intro e
  apply h
  simp only [expand] at e
  have e2 : x * y * days = z * days := by
    rw [← e, Nat.mul_comm x y, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hd e2

/-- For every number of days: where the ratios do multiply, the two ways agree. -/
theorem paths_agree (x y z days : Nat) (h : x * y = z) :
    expand y (expand x days) = expand z days := by
  simp only [expand]
  rw [← h, Nat.mul_comm x y, Nat.mul_assoc]

/-- Imprisonment into service restriction: three days for one directly, six
through restriction of liberty. For every term the second is twice the first. -/
theorem through_restriction_is_twice_direct (days : Nat) :
    expand 3 (expand 2 days) = 2 * expand 3 days := by
  simp only [expand]
  omega

/-- The same for community works: sixteen hours through restriction of
liberty, eight directly. -/
theorem through_restriction_doubles_the_hours (days : Nat) :
    expand 8 (expand 2 days) = 2 * expand 8 days := by
  simp only [expand]
  omega

/-- The test for broken triangles is not empty: it finds one in a made-up table
and none where the ratios multiply. -/
example :
    brokenTriangles
      [{ point := 1, index := 1, line := 1, upper := Kind.imprisonment, lower := Kind.restriction,
         amount := 2, unit := TimeUnit.day },
       { point := 1, index := 2, line := 2, upper := Kind.restriction, lower := Kind.correctional,
         amount := 3, unit := TimeUnit.day },
       { point := 1, index := 3, line := 3, upper := Kind.imprisonment, lower := Kind.correctional,
         amount := 5, unit := TimeUnit.day }] =
      [(Kind.imprisonment, Kind.restriction, Kind.correctional, 6, 5)] := by decide

example :
    brokenTriangles
      [{ point := 1, index := 1, line := 1, upper := Kind.imprisonment, lower := Kind.restriction,
         amount := 2, unit := TimeUnit.day },
       { point := 1, index := 2, line := 2, upper := Kind.restriction, lower := Kind.correctional,
         amount := 3, unit := TimeUnit.day },
       { point := 1, index := 3, line := 3, upper := Kind.imprisonment, lower := Kind.correctional,
         amount := 6, unit := TimeUnit.day }] = [] := by decide

end CriminalConversion
