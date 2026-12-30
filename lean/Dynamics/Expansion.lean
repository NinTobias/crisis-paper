module

public import Dynamics.System

/-!
# Proposition 9: the second iterate expands in the coordinate `y = √(1 - b/|x|)`
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t : ℝ}

/-- **Proposition 9.** Let `0 < c ≤ c*` and let `x = -t < -b` with `T x < -b`, `x ≠ -1` and
`x ≠ x*`. In the coordinate `y` the derivative of the second iterate exceeds `1.09` in absolute
value, and `2.02` when `t` is in the neighbourhood `[1.76, 1.766]` of `|x*|`. -/
theorem expansion (S : Sub w t₀ cs c a b) (ht : b < t) (h1 : t ≠ 1) (hw : t ≠ 1 / w)
    (hT : f c (f c (-t)) < -b) :
    ∃ s', HasDerivAt (fun y => eta b (-f c (f c (-xi b y)))) s' (eta b t) ∧ 1.09 < |s'| ∧
      (t ∈ Icc 1.76 1.766 → 2.02 < |s'|) := by
  let i : Idx w t₀ cs c := ⟨c, a, b, S, le_rfl⟩
  have hb : 0 < b := i.b_pos
  have hy := eta_memO hb ht
  have hxi : xi b (eta b t) = t := xi_eta hb ht.le
  have hτ : b < Tm c t := by unfold Tm; linarith
  have h2 := (eta_memO hb hτ).1
  have h3 := hb.trans hτ
  have h4 := hb.trans ht
  have h5 := hy.1
  -- from an upper bound for the weight to a lower bound for the derivative
  have fin : ∀ g d G : ℝ, 0 < G → HasDerivAt (Tm c) d t →
      g * |d| * (t ^ 2 * eta b t) = Tm c t ^ 2 * eta b (Tm c t) → g ≤ G →
      HasDerivAt (fun y => eta b (-f c (f c (-xi b y))))
        (d * (t ^ 2 * eta b t) / (Tm c t ^ 2 * eta b (Tm c t))) (eta b t) ∧
      1 / G ≤ |d * (t ^ 2 * eta b t) / (Tm c t ^ 2 * eta b (Tm c t))| := by
    intro g d G hG hd he hg
    have k1 := hasDerivAt_fwd hb (τ := Tm c) hy (by rw [hxi]; exact hd) (by rw [hxi]; exact hτ)
    rw [hxi] at k1
    refine ⟨k1, ?_⟩
    have p1 : 0 < t ^ 2 * eta b t := by positivity
    have p2 : 0 < Tm c t ^ 2 * eta b (Tm c t) := by positivity
    rw [abs_div, abs_mul, abs_of_pos p1, abs_of_pos p2, div_le_div_iff₀ hG p2, one_mul, ← he]
    have : g * |d| * (t ^ 2 * eta b t) ≤ G * |d| * (t ^ 2 * eta b t) := by gcongr
    linarith
  rcases lt_or_gt_of_ne h1 with h | h
  · obtain ⟨k1, k2⟩ := fin (gL c b t) (Tm' w c t) 0.917 (by norm_num) (hasDerivAt_Tm_lt i ht.le h) (by
      have := gt_mul_left i ⟨ht, h⟩
      rw [Tm', ite_eq_left h]
      have e : Tm c t = phi c (phi c t) := Tm_lt i t
      rw [e]; exact this) (gL_le i ⟨ht, h⟩)
    exact ⟨_, k1, lt_of_lt_of_le (by norm_num) k2, fun hm => by linarith [hm.1]⟩
  · have e : Tm c t = tau w c t := Tm_gt i h
    have hτ' : b < tau w c t := by rw [← e]; exact hτ
    have he : gR w c b t * |Tm' w c t| * (t ^ 2 * eta b t) = Tm c t ^ 2 * eta b (Tm c t) := by
      rw [Tm', ite_eq_right (not_lt.mpr h.le), e]; exact gt_mul_right i h hw
    obtain ⟨k1, k2⟩ := fin _ _ 0.917 (by norm_num) (hasDerivAt_Tm_gt i h) he
      ((gR_le i h hw hτ').trans (by norm_num))
    refine ⟨_, k1, lt_of_lt_of_le (by norm_num) k2, fun hm => ?_⟩
    obtain ⟨-, k3⟩ := fin _ _ 0.4939 (by norm_num) (hasDerivAt_Tm_gt i h) he
      (gR_le_near i hm.1 hm.2 hw hτ')
    exact lt_of_lt_of_le (by norm_num) k3

end Crisis
