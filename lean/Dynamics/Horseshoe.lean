import CrisisEntropy

/-!
# Proposition 15: positive entropy up to `c₁`

For `0 < c < c₁` the second iterate maps each of the intervals `[-∞, x*]` and `[x*, -1]` onto a set
that contains `[-∞, -1]`, and the common end point `x*` leaves `[-∞, -1]`.
-/

open Real Set Filter Topology Dynamics

noncomputable section

namespace Crisis

/-- The unique uniform structure of the compact Hausdorff space `[-∞, +∞]`. -/
local instance : UniformSpace EReal := uniformSpaceOfCompactR1


variable {a b c t₀ w : ℝ}

theorem entropy_two (W : IsOmega w) (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) :
    ((Real.log 2 / 2 : ℝ) : EReal) ≤ coverEntropy (fhat c) (Icc ⊥ ((-1 : ℝ) : EReal)) := by
  obtain ⟨a, b, H⟩ := exists_cycle ht hc hc1
  have S : Setup w c a b := ⟨W, hc, H⟩
  have hw := one_lt_inv W
  have hβ : beta w c < 1 := beta_lt_one W hc (hc1.trans (c1_lt ht))
  have hcont := S.continuous_TT
  have hle : ((-(1 / w) : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have hβ' : ((-1 : ℝ) : EReal) < ((-beta w c : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  set F : Set EReal := Icc ⊥ ((-1 : ℝ) : EReal) with hF
  -- the two laps
  have onto0 : F ⊆ TT c '' Icc ⊥ ((-(1 / w) : ℝ) : EReal) := by
    have := intermediate_value_Icc (bot_le : ⊥ ≤ ((-(1 / w) : ℝ) : EReal)) hcont.continuousOn
    rw [S.T_bot, S.T_crit] at this
    exact (Icc_subset_Icc_right hβ'.le).trans this
  have onto1 : F ⊆ TT c '' Icc ((-(1 / w) : ℝ) : EReal) ((-1 : ℝ) : EReal) := by
    have := intermediate_value_Icc' hle hcont.continuousOn
    rw [S.T_neg_one, S.T_crit] at this
    exact (Icc_subset_Icc_right hβ'.le).trans this
  set P : Fin 2 → Set EReal := ![Icc ⊥ ((-(1 / w) : ℝ) : EReal) ∩ TT c ⁻¹' F,
    Icc ((-(1 / w) : ℝ) : EReal) ((-1 : ℝ) : EReal) ∩ TT c ⁻¹' F] with hP
  have hd : Disjoint (P 0) (P 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, -⟩
    have e : x = ((-(1 / w) : ℝ) : EReal) := le_antisymm h1.2 h3.1
    rw [e, mem_preimage, S.T_crit] at h2
    exact absurd h2.2 (not_le.mpr hβ')
  have := entropy_ge_of_onto (g := fhat c) (F := F) (N := 2) (P := P) (by norm_num)
    (fun i => by
      fin_cases i
      · exact isClosed_Icc.inter (isClosed_Icc.preimage hcont)
      · exact isClosed_Icc.inter (isClosed_Icc.preimage hcont))
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij)
    (fun i => by
      fin_cases i
      · exact inter_subset_left.trans (Icc_subset_Icc_right hle)
      · exact inter_subset_left.trans (Icc_subset_Icc_left bot_le))
    (fun i y hy => by
      fin_cases i
      · obtain ⟨x, hx, e⟩ := onto0 hy
        exact ⟨x, ⟨hx, by rw [mem_preimage, e]; exact hy⟩, e⟩
      · obtain ⟨x, hx, e⟩ := onto1 hy
        exact ⟨x, ⟨hx, by rw [mem_preimage, e]; exact hy⟩, e⟩)
    ⟨⊥, bot_le, bot_le⟩
  simpa using this

/-- **Proposition 15**: between the crisis and `c₁` the entropy on `K̄` lies in `[ln 2/2, ln 3/2]`. -/
theorem entropy_between (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) :
    ((Real.log 2 / 2 : ℝ) : EReal) ≤ coverEntropy (fhat c) (XX b ∪ YY w c a) ∧
      coverEntropy (fhat c) (XX b ∪ YY w c a) ≤ ((Real.log 3 / 2 : ℝ) : EReal) := by
  refine ⟨(entropy_two W ht (hcs.trans_le hle) hc1).trans (coverEntropy_monotone _ ?_),
    entropy_above W ht hcs C hle hc1 H⟩
  refine Subset.trans (Icc_subset_Icc_right ?_) subset_union_left
  exact EReal.coe_le_coe_iff.mpr (by linarith [H.b_lt_one])

end Crisis
