import CrisisEntropy
import CrisisDigits
import Dynamics

/-!
Lists the axioms behind every main theorem. Only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` may appear, in particular neither `sorryAx` (a gap in a proof)
nor `Lean.ofReduceBool` (trust in compiled code).
-/

open Crisis

-- Theorem 1, Lemmas 2 and 3
#print axioms existsUnique_fixed
#print axioms IsFixed.hasDerivAt
#print axioms IsFixed.attracting_iff
#print axioms R_strictMonoOn
#print axioms multiplier_gt_one
-- Theorem 4 and Corollary 5
#print axioms exists_cycle
#print axioms IsCycle.unique
#print axioms IsCycle.repelling
#print axioms no_cycle
#print axioms continuousOn_b
#print axioms tendsto_b_zero
#print axioms tendsto_b_c1
#print axioms tendsto_fixed_all
-- Theorem 6
#print axioms main
#print axioms existsUnique_crisis
#print axioms K_invariant
#print axioms not_K_invariant
#print axioms crit_iff
-- Theorem 7
#print axioms continuous_fhat
#print axioms entropy_crisis
#print axioms entropy_below
#print axioms Setup.exists_periodic
#print axioms Setup.infinite_periodic
-- Digits and the second 2-cycle
#print axioms crisis_digits
#print axioms t0_digits
#print axioms c1_digits
#print axioms crit_digits
#print axioms other_cycle
-- Proposition 9
#print axioms expansion
-- Lemmas 10 and 11
#print axioms Transfer.Good.lasota_yorke
#print axioms uniform
#print axioms Transfer.Good.near_cyl
#print axioms Transfer.Good.escape
-- Theorem 12
#print axioms attractor
-- Theorem 13
#print axioms existsUnique_q
#print axioms below_crisis
-- Theorem 14
#print axioms lifetime_bounds
-- Proposition 15
#print axioms entropy_two
#print axioms entropy_between
