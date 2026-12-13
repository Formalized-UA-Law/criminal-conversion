import CriminalConversion.Basic

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace CriminalConversion.Generated

open CriminalConversion

/- Corpus commit `736055ecb1cecf8a1a739a04ae59545ebcbd44fd`. -/

/-- Part one of article 72: one day of `upper` answers `amount` units of `lower`. -/
def rules : List Rule := [
  { point := 1, index := 1, line := 1764, upper := Kind.imprisonment, lower := Kind.battalion, amount := 1, unit := TimeUnit.day },
  { point := 1, index := 2, line := 1764, upper := Kind.imprisonment, lower := Kind.arrest, amount := 1, unit := TimeUnit.day },
  { point := 1, index := 3, line := 1767, upper := Kind.imprisonment, lower := Kind.probation, amount := 2, unit := TimeUnit.day },
  { point := 1, index := 4, line := 1770, upper := Kind.imprisonment, lower := Kind.restriction, amount := 2, unit := TimeUnit.day },
  { point := 1, index := 5, line := 1773, upper := Kind.imprisonment, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day },
  { point := 1, index := 6, line := 1773, upper := Kind.imprisonment, lower := Kind.correctional, amount := 3, unit := TimeUnit.day },
  { point := 1, index := 7, line := 1776, upper := Kind.imprisonment, lower := Kind.community, amount := 8, unit := TimeUnit.hour },
  { point := 2, index := 8, line := 1782, upper := Kind.battalion, lower := Kind.restriction, amount := 2, unit := TimeUnit.day },
  { point := 2, index := 9, line := 1782, upper := Kind.arrest, lower := Kind.restriction, amount := 2, unit := TimeUnit.day },
  { point := 2, index := 10, line := 1785, upper := Kind.battalion, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day },
  { point := 2, index := 11, line := 1785, upper := Kind.arrest, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day },
  { point := 2, index := 12, line := 1785, upper := Kind.battalion, lower := Kind.correctional, amount := 3, unit := TimeUnit.day },
  { point := 2, index := 13, line := 1785, upper := Kind.arrest, lower := Kind.correctional, amount := 3, unit := TimeUnit.day },
  { point := 2, index := 14, line := 1788, upper := Kind.battalion, lower := Kind.probation, amount := 2, unit := TimeUnit.day },
  { point := 2, index := 15, line := 1788, upper := Kind.arrest, lower := Kind.probation, amount := 2, unit := TimeUnit.day },
  { point := 3, index := 16, line := 1791, upper := Kind.restriction, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day },
  { point := 3, index := 17, line := 1791, upper := Kind.restriction, lower := Kind.correctional, amount := 3, unit := TimeUnit.day },
  { point := 4, index := 18, line := 1794, upper := Kind.restriction, lower := Kind.community, amount := 8, unit := TimeUnit.hour },
  { point := 4, index := 19, line := 1794, upper := Kind.arrest, lower := Kind.community, amount := 8, unit := TimeUnit.hour },
  { point := 5, index := 20, line := 1797, upper := Kind.restriction, lower := Kind.probation, amount := 1, unit := TimeUnit.day },
]

/-- The position of each kind in the list of article 51. -/
def listOrder : List ListEntry := [
  { kind := Kind.community, position := 5, line := 1215 },
  { kind := Kind.correctional, position := 6, line := 1218 },
  { kind := Kind.serviceRestriction, position := 7, line := 1221 },
  { kind := Kind.probation, position := 9, line := 1227 },
  { kind := Kind.arrest, position := 10, line := 1230 },
  { kind := Kind.restriction, position := 11, line := 1233 },
  { kind := Kind.battalion, position := 12, line := 1236 },
  { kind := Kind.imprisonment, position := 13, line := 1239 },
]

/-- Part seven of article 72: so many days of round-the-clock house arrest
answer one day of imprisonment. -/
def houseArrestDays : Nat := 3

theorem rules_ok : rulesOk rules = true := by decide
theorem rule_count : rules.length = 20 := rfl
theorem list_order_count : listOrder.length = 8 := rfl

/-- No pair of kinds has two ratios. -/
theorem one_ratio_per_pair : pairsDistinct rules = true := by decide

/-- Community works are counted in hours and every other kind in days. -/
theorem hours_only_for_community :
    rules.all (fun r => (r.unit == TimeUnit.hour) == (r.lower == Kind.community)) = true := by
  decide

/-- Every kind of part one has a position in the list of article 51. -/
theorem every_kind_is_listed :
    allKinds.all (fun k => (positionOf listOrder k).isSome) = true := by decide

/-- The triangles of ratios that do not multiply: going through the middle kind
gives `via`, the direct ratio gives `direct`. -/
theorem broken_triangles :
    brokenTriangles rules = [(Kind.imprisonment, Kind.restriction, Kind.serviceRestriction, 6, 3), (Kind.imprisonment, Kind.restriction, Kind.correctional, 6, 3), (Kind.imprisonment, Kind.restriction, Kind.community, 16, 8), (Kind.battalion, Kind.restriction, Kind.serviceRestriction, 6, 3), (Kind.battalion, Kind.restriction, Kind.correctional, 6, 3), (Kind.arrest, Kind.restriction, Kind.serviceRestriction, 6, 3), (Kind.arrest, Kind.restriction, Kind.correctional, 6, 3), (Kind.arrest, Kind.restriction, Kind.community, 16, 8)] := by decide

/-- Every broken triangle goes through restriction of liberty, and the way
through it is exactly twice the direct ratio. -/
theorem every_break_is_through_restriction :
    (brokenTriangles rules).all (fun t =>
      (t.2.1 == Kind.restriction) && decide (t.2.2.2.1 = 2 * t.2.2.2.2)) = true := by decide

/-- The pairs of kinds for which part one writes no ratio in either direction. -/
theorem missing_pairs :
    missingPairs rules = [(Kind.battalion, Kind.arrest), (Kind.battalion, Kind.community), (Kind.probation, Kind.serviceRestriction), (Kind.probation, Kind.correctional), (Kind.probation, Kind.community), (Kind.serviceRestriction, Kind.correctional), (Kind.serviceRestriction, Kind.community), (Kind.correctional, Kind.community)] := by decide

/-- The ratios whose stricter side stands earlier in the list of article 51
than their milder side. -/
theorem against_list_order :
    againstListOrder rules listOrder = [(Kind.arrest, Kind.restriction, 1782)] := by decide

/-- The three ratios of one broken triangle, as stored. -/
theorem triangle_ratios :
    rate rules Kind.imprisonment Kind.restriction = some 2 ∧
      rate rules Kind.restriction Kind.serviceRestriction = some 3 ∧
      rate rules Kind.imprisonment Kind.serviceRestriction = some 3 := by decide

/-- No weights of the kinds agree with every ratio of part one. A weight is
how much one day (or hour) of a kind counts; positive rational weights can be
scaled to natural numbers, so natural numbers lose nothing. -/
theorem no_consistent_weights (w : Kind → Nat) (hpos : 0 < w Kind.serviceRestriction)
    (h : ∀ r, r ∈ rules → w r.upper = r.amount * w r.lower) : False := by
  have h1 := h { point := 1, index := 4, line := 1770, upper := Kind.imprisonment, lower := Kind.restriction, amount := 2, unit := TimeUnit.day } (by simp [rules])
  have h2 := h { point := 3, index := 16, line := 1791, upper := Kind.restriction, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day } (by simp [rules])
  have h3 := h { point := 1, index := 5, line := 1773, upper := Kind.imprisonment, lower := Kind.serviceRestriction, amount := 3, unit := TimeUnit.day } (by simp [rules])
  simp only at h1 h2 h3
  omega

/-- Part two of article 71: joined imprisonment must not exceed so many years. -/
def ordinaryCeiling : Nat := 15

/-- The same where one of the offences is an especially grave crime. -/
def especiallyGraveCeiling : Nat := 25

theorem ceilings_are_ordered : ordinaryCeiling < especiallyGraveCeiling := by decide

/-- The ratios used below, as stored: imprisonment to restriction of liberty,
restriction of liberty to correctional works, imprisonment to correctional works,
and the two ratios to hours of community works. -/
theorem joining_ratios :
    rate rules Kind.imprisonment Kind.restriction = some 2 ∧
      rate rules Kind.restriction Kind.correctional = some 3 ∧
      rate rules Kind.imprisonment Kind.correctional = some 3 ∧
      rate rules Kind.restriction Kind.community = some 8 ∧
      rate rules Kind.imprisonment Kind.community = some 8 := by decide

/-- With the stored ratios, for every term of imprisonment, of restriction of
liberty and of correctional works: joining in two steps, through restriction of
liberty, counts less imprisonment than joining all three at once. Both sides
are in the same scaled unit. -/
theorem staged_joining_counts_less (i r c : Nat) (hc : 0 < c) :
    stagedScaled 2 3 3 i r c < directScaled 2 3 3 i r c :=
  staged_is_less_when_ratios_break _ _ _ i r c (by decide) hc

/-- The difference is one sixth of the correctional term: three parts of the
eighteen that make one unit of imprisonment on this scale. -/
theorem staged_joining_loses_a_sixth (i r c : Nat) :
    directScaled 2 3 3 i r c = stagedScaled 2 3 3 i r c + 3 * c ∧
      2 * 3 * 3 = 18 := by
  refine ⟨?_, by decide⟩
  simp only [directScaled, stagedScaled]
  omega

/-- The same for hours of community works. -/
theorem staged_joining_counts_fewer_hours (i r g : Nat) (hg : 0 < g) :
    stagedScaled 2 8 8 i r g < directScaled 2 8 8 i r g :=
  staged_is_less_when_ratios_break _ _ _ i r g (by decide) hg

end CriminalConversion.Generated
