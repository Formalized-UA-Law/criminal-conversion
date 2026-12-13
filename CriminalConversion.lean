import CriminalConversion.Basic
import CriminalConversion.Generated

open CriminalConversion.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms rules_ok
#print axioms broken_triangles
#print axioms missing_pairs
#print axioms against_list_order
#print axioms no_consistent_weights
#print axioms CriminalConversion.paths_differ
