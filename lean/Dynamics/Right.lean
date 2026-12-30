module

public import Dynamics.Slices

/-!
# Proposition 9: the second iterate is expanding

`speed_right` and `speed_left` are the bounds `1.19 ≤ |S'|²` for `t = |x| > 1` and `1.2 ≤ |S'|²` for
`b < t < 1`, multiplied out.
-/

@[expose] public section

open Real Set

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t : ℝ}

/-! ### Numerical facts at the crisis -/

lemma w_lo (W : IsOmega w) : 0.56714 < w := lt_of_lt_of_le (by norm_num) (w_bounds W).1
lemma w_hi (W : IsOmega w) : w < 0.56715 := lt_of_le_of_lt (w_bounds W).2 (by norm_num)
lemma kap_lo (W : IsOmega w) : 0.09726 < kap w := lt_of_lt_of_le (by norm_num) (kap_bounds W).1
lemma kap_hi (W : IsOmega w) : kap w < 0.0972602 := lt_of_le_of_lt (kap_bounds W).2 (by norm_num)

lemma winv_lo (W : IsOmega w) : 1.7632 < 1 / w := by
  rw [lt_div_iff₀ W.pos]; have := (w_bounds W).2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left this (by norm_num)) (by norm_num)

lemma winv_hi (W : IsOmega w) : 1 / w < 1.76323 := by
  rw [div_lt_iff₀ W.pos]; have := (w_bounds W).1
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left this (by norm_num))

lemma m_lo (W : IsOmega w) : 2.3303 < w + 1 / w := by linarith [w_lo W, winv_lo W]
lemma m_hi (W : IsOmega w) : w + 1 / w < 2.3304 := by linarith [w_hi W, winv_hi W]

structure CrisisNum (cs : ℝ) : Prop where
  lo : 0.20733142 < cs
  hi : cs < 0.20733143

lemma crisisNum (W : IsOmega w) (ht : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs) :
    CrisisNum cs := by
  obtain ⟨h1, h2⟩ := crisis_digits W ht hcs C
  exact ⟨lt_trans (by norm_num) h1, lt_trans h2 (by norm_num)⟩

lemma L_cs (N : CrisisNum cs) : 1.5734 ≤ L cs ∧ L cs ≤ 1.5735 := by
  have h0 : 0 < cs := lt_trans (by norm_num) N.lo
  constructor
  · apply le_L_of h0
    have := exp_le_of_check (15734 / 10000) 4 10 (48231 / 10000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    nlinarith [N.hi, exp_pos (7867 / 5000 : ℝ)]
  · apply L_le_of h0
    have := exp_ge_of_check (15735 / 10000) 4 10 (48233 / 10000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    nlinarith [N.lo]

/-! ### The case `t > 1` -/

/-- `D(t) = t - ln ln t - (Ω + 1/Ω)`, which vanishes at `t* = 1/Ω`. -/
def Dt (w t : ℝ) : ℝ := t - log (log t) - (w + 1 / w)

/-- `t - 1/ln t`. -/
def rr (t : ℝ) : ℝ := t - 1 / log t

lemma log_le_tangent (W : IsOmega w) (ht : 1 < t) : log t ≤ w * t + w - 1 := by
  have h := log_le_sub_one_of_pos (mul_pos W.pos (by linarith : 0 < t))
  rw [log_mul W.pos.ne' (by linarith), W.log_eq] at h; linarith

lemma Dt_nonneg (W : IsOmega w) (ht : 1 < t) : 0 ≤ Dt w t := by
  have hl := log_pos ht
  have h1 := log_le_tangent W ht
  have h2 := log_le_sub_one_of_pos (div_pos hl W.pos)
  rw [log_div hl.ne' W.pos.ne', W.log_eq] at h2
  have h3 : log t / w ≤ t + 1 - 1 / w := by
    rw [div_le_iff₀ W.pos]; have : 1 / w * w = 1 := by field_simp [W.pos.ne']
    nlinarith
  unfold Dt; linarith

lemma log_winv (W : IsOmega w) : log (1 / w) = w := by
  rw [one_div, log_inv, W.log_eq, neg_neg]

lemma Dt_crit (W : IsOmega w) : Dt w (1 / w) = 0 := by
  unfold Dt; rw [log_winv W, W.log_eq]; ring

lemma rr_crit (W : IsOmega w) : rr (1 / w) = 0 := by
  unfold rr; rw [log_winv W]; ring

lemma hasDerivAt_loglog (ht : 1 < t) : HasDerivAt (fun t => log (log t)) (1 / (t * log t)) t := by
  have hl := log_pos ht
  refine HasDerivAt.congr_deriv ((hasDerivAt_log (by linarith)).log hl.ne') ?_
  field_simp

lemma hasDerivAt_Dt (ht : 1 < t) : HasDerivAt (Dt w) (rr t / t) t := by
  have hl := log_pos ht
  have h := ((hasDerivAt_id t).sub (hasDerivAt_loglog ht)).sub_const (w + 1 / w)
  refine HasDerivAt.congr_deriv h ?_
  unfold rr; field_simp

lemma hasDerivAt_rr (ht : 1 < t) : HasDerivAt rr (1 + 1 / (t * log t ^ 2)) t := by
  have hl := log_pos ht
  have h := (hasDerivAt_id t).sub ((hasDerivAt_log (by linarith : t ≠ 0)).inv hl.ne')
  have e : rr = fun t => id t - (log t)⁻¹ := by funext t; simp [rr]
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  field_simp; ring

lemma rr_mono {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : rr s ≤ rr t := by
  unfold rr
  have := one_div_le_one_div_of_le (log_pos hs) (log_le_log (by linarith) hst)
  linarith

/-- `(t - 1/ln t)² ≥ κ D(t)` on an interval where `2 t + 2 / ln² t ≥ κ`. -/
lemma sq_ge_left (W : IsOmega w) {κ : ℝ} (h1 : 1 < t) (h2 : t ≤ 1 / w)
    (hκ : ∀ s ∈ Icc t (1 / w), κ ≤ 2 * s + 2 / log s ^ 2) : κ * Dt w t ≤ rr t ^ 2 := by
  have hd : ∀ s ∈ Icc t (1 / w), HasDerivAt (fun s => rr s ^ 2 - κ * Dt w s)
      (rr s / s * (2 * s + 2 / log s ^ 2 - κ)) s := by
    intro s hs
    have hs1 : 1 < s := h1.trans_le hs.1
    have hl := log_pos hs1
    refine HasDerivAt.congr_deriv (((hasDerivAt_rr hs1).pow 2).sub
      ((hasDerivAt_Dt hs1).const_mul κ)) ?_
    field_simp; ring
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc t (1 / w))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]
      have h3 : rr s ≤ 0 := by rw [← rr_crit W]; exact rr_mono (h1.trans_le hs'.1) hs'.2
      have h4 : 0 < s := by linarith [hs'.1]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3 h4.le)
        (by linarith [hκ s hs']))
  have := hm (left_mem_Icc.mpr h2) (right_mem_Icc.mpr h2) h2
  simp only [Dt_crit W, rr_crit W] at this
  linarith

lemma sq_ge_right (W : IsOmega w) {κ : ℝ} (h2 : 1 / w ≤ t)
    (hκ : ∀ s ∈ Icc (1 / w) t, κ ≤ 2 * s + 2 / log s ^ 2) : κ * Dt w t ≤ rr t ^ 2 := by
  have h1 : 1 < 1 / w := lt_trans (by norm_num) (winv_lo W)
  have hd : ∀ s ∈ Icc (1 / w) t, HasDerivAt (fun s => rr s ^ 2 - κ * Dt w s)
      (rr s / s * (2 * s + 2 / log s ^ 2 - κ)) s := by
    intro s hs
    have hs1 : 1 < s := h1.trans_le hs.1
    have hl := log_pos hs1
    refine HasDerivAt.congr_deriv (((hasDerivAt_rr hs1).pow 2).sub
      ((hasDerivAt_Dt hs1).const_mul κ)) ?_
    field_simp; ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (1 / w) t)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]
      have h3 : 0 ≤ rr s := by rw [← rr_crit W]; exact rr_mono h1 hs'.1
      have h4 : 0 < s := by linarith [hs'.1]
      exact mul_nonneg (div_nonneg h3 h4.le) (by linarith [hκ s hs']))
  have := hm (left_mem_Icc.mpr h2) (right_mem_Icc.mpr h2) h2
  simp only [Dt_crit W, rr_crit W] at this
  linarith

lemma kappa_left (W : IsOmega w) {s : ℝ} (h1 : 1 < s) (h2 : s ≤ 1 / w) :
    9.74 ≤ 2 * s + 2 / log s ^ 2 := by
  have hw := W.pos
  have hl := log_pos h1
  have hz := log_le_tangent W h1
  set z := w * s + w - 1 with hzdef
  have hz0 : 0 < z := hl.trans_le hz
  have hzw : z ≤ w := by
    have : w * s ≤ 1 := by
      calc w * s ≤ w * (1 / w) := by gcongr
        _ = 1 := by field_simp
    linarith
  have e1 : 2 / z ^ 2 ≤ 2 / log s ^ 2 := by gcongr
  have hw1 := W.lt_one
  have e2 : 2 / w ^ 2 + 2 * (w - z) / w ≤ 2 / z ^ 2 := by
    rw [div_add_div _ _ (by positivity) hw.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ w - z := by linarith
    have h4 : z ^ 2 * w ^ 2 * (w - z) ≤ w * ((w + z) * (w - z)) := by
      have : z ^ 2 * w ^ 2 ≤ w * (w + z) := by
        have a1 : z ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg w)]
      nlinarith
    nlinarith
  have e3 : 2 * s = 2 / w - 2 * (w - z) / w := by rw [hzdef]; field_simp; ring
  have e4 : 2 / w ^ 2 = 2 * (1 / w) ^ 2 := by field_simp
  have e5 : 2 / w = 2 * (1 / w) := by ring
  have := winv_lo W
  rw [e4] at e2; rw [e5] at e3
  nlinarith

lemma log_three_lt : log 3 < 1.0987 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_ge_of_check (10987 / 10000) 4 10 (300025 / 100000) (by decide +kernel)
  push_cast at this; norm_num at this ⊢; linarith

lemma one_lt_log_three : 1 < log 3 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans exp_one_lt_d9 (by norm_num)

/-- The inequality for all `t > 1`. -/
theorem ineq1 (W : IsOmega w) (ht : 1 < t) :
    0.063 * (3.9045 + Dt w t) ^ 3 * Dt w t ≤ rr t ^ 2 * (t * (t - 1)) := by
  have hD0 := Dt_nonneg W ht
  have hl := log_pos ht
  have hm := m_lo W
  have fin : ∀ κ : ℝ, 0 ≤ κ → κ * Dt w t ≤ rr t ^ 2 →
      0.063 * (3.9045 + Dt w t) ^ 3 ≤ κ * (t * (t - 1)) →
      0.063 * (3.9045 + Dt w t) ^ 3 * Dt w t ≤ rr t ^ 2 * (t * (t - 1)) := by
    intro κ _ h1 h2
    calc 0.063 * (3.9045 + Dt w t) ^ 3 * Dt w t ≤ κ * (t * (t - 1)) * Dt w t := by gcongr
      _ = κ * Dt w t * (t * (t - 1)) := by ring
      _ ≤ rr t ^ 2 * (t * (t - 1)) := by
        have : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
        gcongr
  rcases le_or_gt t 1.36 with h1 | h1
  · have hu : 0 < t - 1 := by linarith
    have key : Ineq1 (1 + (t - 1)) := by
      rcases le_or_gt (t - 1) (1 / 400) with h | h
      · exact ineq1_small hu h
      · exact ineq1_mid h (by norm_num at h1 ⊢; linarith)
    rw [show 1 + (t - 1) = t by ring] at key
    exact key _ hD0 (by unfold Dt; linarith)
  rcases le_or_gt t (1 / w) with h2 | h2
  · refine fin 9.7 (by norm_num) (sq_ge_left W ht h2 fun s hs =>
      le_trans (by norm_num) (kappa_left W (ht.trans_le hs.1) hs.2)) ?_
    have hD : Dt w t ≤ t - 1.14 := by
      have h3 := log_lower (show 0 < t - 1 by linarith)
      rw [show 1 + (t - 1) = t by ring] at h3
      have h4 : (0.305 : ℝ) ≤ log t := by
        refine le_trans ?_ h3
        rw [le_div_iff₀ (by linarith)]; linarith
      have h5 : -1.19 ≤ log (log t) := by
        rw [le_log_iff_exp_le hl]
        refine le_trans ?_ h4
        rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
        have := exp_ge_of_check (119 / 100) 4 10 (3285 / 1000) (by decide +kernel)
        push_cast at this; norm_num at this ⊢; linarith
      unfold Dt; linarith
    have hhi := winv_hi W
    have h6 : 3.9045 + Dt w t ≤ 2.7645 + t := by linarith
    calc 0.063 * (3.9045 + Dt w t) ^ 3 ≤ 0.063 * (2.7645 + t) ^ 3 := by gcongr
      _ ≤ 9.7 * (t * (t - 1)) := by
        obtain ⟨z, hz⟩ : ∃ z, z = t - 1.36 := ⟨_, rfl⟩
        have e : t = z + 1.36 := by linarith
        have hz0 : 0 ≤ z := by linarith
        have hz1 : z ≤ 0.41 := by linarith
        rw [e]; nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1), mul_nonneg hz0 hz0]
  rcases le_or_gt t 3 with h3 | h3
  · have hlo := winv_lo W
    refine fin 5.1 (by norm_num) (sq_ge_right W h2.le fun s hs => ?_) ?_
    · have hs1 : 1 < s := by linarith [hs.1]
      have hls := log_pos hs1
      have h4 : log s ≤ 1.0987 :=
        (log_le_log (by linarith) (hs.2.trans h3)).trans log_three_lt.le
      have h5 : 2 / 1.0987 ^ 2 ≤ 2 / log s ^ 2 := by gcongr
      norm_num at h5 ⊢; linarith [hs.1]
    · have hD : Dt w t ≤ t - 1.7632 := by
        have h4 : w ≤ log t := by
          rw [← log_winv W]; exact log_le_log (by linarith) h2.le
        have h5 := log_le_log W.pos h4
        rw [W.log_eq] at h5
        unfold Dt; linarith
      have h6 : 3.9045 + Dt w t ≤ 2.1413 + t := by linarith
      calc 0.063 * (3.9045 + Dt w t) ^ 3 ≤ 0.063 * (2.1413 + t) ^ 3 := by gcongr
        _ ≤ 5.1 * (t * (t - 1)) := by
          obtain ⟨z, hz⟩ : ∃ z, z = t - 1.7632 := ⟨_, rfl⟩
          have e : t = z + 1.7632 := by linarith
          have hz0 : 0 ≤ z := by linarith
          have hz1 : z ≤ 1.24 := by linarith
          rw [e]; nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1), mul_nonneg hz0 hz0]
  · have h4 : 1 ≤ log t := one_lt_log_three.le.trans (log_le_log (by norm_num) h3.le)
    have h5 : t - 1 ≤ rr t := by
      unfold rr
      have : 1 / log t ≤ 1 := by rw [div_le_one hl]; exact h4
      linarith
    have hD : Dt w t ≤ t - 2.33 := by
      have := log_nonneg h4
      unfold Dt; linarith
    have h6 : 3.9045 + Dt w t ≤ 1.5745 + t := by linarith
    calc 0.063 * (3.9045 + Dt w t) ^ 3 * Dt w t ≤ 0.063 * (1.5745 + t) ^ 3 * (t - 2.33) := by gcongr
      _ ≤ (t - 1) ^ 2 * (t * (t - 1)) := by
        obtain ⟨z, hz⟩ : ∃ z, z = t - 3 := ⟨_, rfl⟩
        have e : t = z + 3 := by linarith
        have hz0 : 0 ≤ z := by linarith
        rw [e]; ring_nf
        have := pow_nonneg hz0 2; have := pow_nonneg hz0 3; have := pow_nonneg hz0 4
        linarith
      _ ≤ rr t ^ 2 * (t * (t - 1)) := by
        have : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ t - 1 := by linarith
        gcongr

end Crisis
