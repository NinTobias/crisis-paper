import CrisisEntropy
import CrisisDigits
import CrisisAbove
import MainTheorem

/-!
Lists the axioms behind every main theorem. Only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` may appear, in particular neither `sorryAx` (a gap in a proof)
nor `Lean.ofReduceBool` (trust in compiled code).
-/

open Crisis

-- Main Theorem
#print axioms main_theorem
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
#print axioms IsB.strictAntiOn
#print axioms IsB.hasDerivAt
#print axioms IsB.hasDerivAt_a
#print axioms IsB.continuousOn_deriv
#print axioms tendsto_b_zero
#print axioms tendsto_b_c1
#print axioms tendsto_fixed_all
-- Theorem 6
#print axioms existsUnique_crisis
#print axioms K_invariant
#print axioms K_not_tendsto
#print axioms crit_tendsto
#print axioms crit_iff
#print axioms Kbar_invariant
#print axioms Kbar_not_invariant
#print axioms trap_apart
#print axioms trap_maps
#print axioms trap_enter
#print axioms trap_dist
#print axioms crit_meets_iff
-- Theorem 7
#print axioms continuous_fhat
#print axioms entropy_crisis
#print axioms entropy_below
#print axioms entropy_between
-- Section 8
#print axioms crisis_digits
#print axioms t0_digits
#print axioms c1_digits
#print axioms crit_digits
-- Proposition 9
#print axioms expansion
-- Lemmas 10 and 11
#print axioms Transfer.Good.lasota_yorke
#print axioms uniform
#print axioms reg_omL
#print axioms reg_omR
#print axioms reg_omI
#print axioms Transfer.minor
#print axioms Transfer.Good.escape_cone
-- Theorem 12
#print axioms attractor
#print axioms milnor
-- Theorem 13
#print axioms existsUnique_q
#print axioms below_crisis
-- Theorem 14
#print axioms lifetime_bounds
