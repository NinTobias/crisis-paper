import Dynamics.SpeedLeft
import Dynamics.Regular

/-!
# The parameter-free factors of the weight, for `t > 1`
-/

open Real Set

noncomputable section

namespace Crisis

variable {w t : ℝ}

/-- `M(t) = t - ln ln t`. -/
def Mt (t : ℝ) : ℝ := t - log (log t)

lemma Mt_eq (w t : ℝ) : Mt t = Dt w t + (w + 1 / w) := by unfold Mt Dt; ring

lemma one_lt_winv (W : IsOmega w) : 1 < 1 / w := lt_trans (by norm_num) (winv_lo W)

lemma hasDerivAt_p (ht : 1 < t) : HasDerivAt (fun t => 1 / log t) (-((1 / log t) ^ 2 / t)) t := by
  have hl := log_pos ht
  have h := (hasDerivAt_log (by linarith : t ≠ 0)).inv hl.ne'
  have e : (fun t => 1 / log t) = fun t => (log t)⁻¹ := by funext t; rw [one_div]
  rw [e]; refine HasDerivAt.congr_deriv h ?_
  field_simp

lemma hasDerivAt_rr' (ht : 1 < t) : HasDerivAt rr (1 + (1 / log t) ^ 2 / t) t := by
  refine HasDerivAt.congr_deriv (hasDerivAt_rr ht) ?_
  have := log_pos ht; field_simp

lemma rr_neg (W : IsOmega w) (h1 : 1 < t) (h2 : t < 1 / w) : rr t < 0 := by
  have h3 : log t < w := by rw [← log_winv W]; exact log_lt_log (by linarith) h2
  have : 1 / w < 1 / log t := one_div_lt_one_div_of_lt (log_pos h1) h3
  unfold rr; linarith

lemma rr_pos (W : IsOmega w) (h2 : 1 / w < t) : 0 < rr t := by
  have h1 := one_lt_winv W
  have h3 : w < log t := by rw [← log_winv W]; exact log_lt_log (by linarith) h2
  have : 1 / log t < 1 / w := one_div_lt_one_div_of_lt W.pos h3
  unfold rr; linarith

lemma Dt_mono (W : IsOmega w) : MonotoneOn (Dt w) (Ici (1 / w)) := by
  have h1 := one_lt_winv W
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s hs => (hasDerivAt_Dt (h1.trans_le hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_Dt (h1.trans_le (interior_subset hs))).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [interior_Ici] at hs
  rw [(hasDerivAt_Dt (h1.trans hs)).deriv]
  exact div_nonneg (rr_pos W hs).le (by linarith [mem_Ioi.mp hs])

lemma Dt_anti (W : IsOmega w) : AntitoneOn (Dt w) (Ioc 1 (1 / w)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun s hs => (hasDerivAt_Dt hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_Dt (interior_subset hs).1).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [interior_Ioc] at hs
  rw [(hasDerivAt_Dt hs.1).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (rr_neg W hs.1 hs.2).le (by linarith [hs.1])

lemma Dt_pos (W : IsOmega w) (h1 : 1 < t) (h2 : t ≠ 1 / w) : 0 < Dt w t := by
  have h3 := one_lt_winv W
  have hD := Dt_nonneg W h1
  have hr : 0 < rr t ^ 2 := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact sq_pos_of_neg (rr_neg W h1 h)
    · have := rr_pos W h; positivity
  rcases hD.lt_or_eq with h | h
  · exact h
  exfalso
  -- a zero of `D` would be a minimum
  have hmin : IsLocalMin (Dt w) t := by
    filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
    rw [← h]; exact Dt_nonneg W hs
  have h4 := hmin.hasDerivAt_eq_zero (hasDerivAt_Dt h1)
  have h5 : rr t = 0 := by
    rcases div_eq_zero_iff.mp h4 with h | h
    · exact h
    · linarith
  rw [h5] at hr; norm_num at hr

lemma log_ten : 2.302 ≤ log 10 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have := exp_le_of_check (2302 / 1000) 4 12 10 (by decide +kernel)
  push_cast at this; norm_num at this ⊢; linarith

lemma log_three_ge : 1.0986 ≤ log 3 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have := exp_le_of_check (10986 / 10000) 4 12 3 (by decide +kernel)
  push_cast at this; norm_num at this ⊢; linarith

/-- Upper bound for `(t - 1/ln t)² / D` to the left of `t*`. -/
lemma upper_left (W : IsOmega w) (h1 : 1 < t) (h2 : t ≤ 1 / w) :
    rr t ^ 2 ≤ Dt w t * (2 * (1 / log t) + 2 * (1 / log t) ^ 2 - 1.3 * rr t ^ 2) := by
  have hd : ∀ s ∈ Ioc 1 (1 / w), HasDerivAt
      (fun s => Dt w s * (2 * (1 / log s) + 2 * (1 / log s) ^ 2 - 1.3 * rr s ^ 2) - rr s ^ 2)
      ((-(rr s ^ 2 * (2 + 1.3 * rr s)) - Dt w s * (2 * (1 / log s) ^ 2 + 4 * (1 / log s) ^ 3 +
        2.6 * rr s * (s + (1 / log s) ^ 2))) / s) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hp := hasDerivAt_p hs.1
    have hr := hasDerivAt_rr' hs.1
    refine HasDerivAt.congr_deriv (((hasDerivAt_Dt hs.1).mul
      (((hp.const_mul 2).add ((hp.pow 2).const_mul 2)).sub ((hr.pow 2).const_mul 1.3))).sub
        (hr.pow 2)) ?_
    have hl := (log_pos hs.1).ne'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, rr]
    push_cast
    field_simp
    ring
  have hm : AntitoneOn (fun s => Dt w s * (2 * (1 / log s) + 2 * (1 / log s) ^ 2 - 1.3 * rr s ^ 2)
      - rr s ^ 2) (Ioc 1 (1 / w)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have hs1 := hs'.1
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have hD := Dt_nonneg W hs1
    have hl := log_pos hs1
    have hr : rr s ≤ 0 := by rw [← rr_crit W]; exact rr_mono hs1 hs'.2
    obtain ⟨p, hp⟩ : ∃ p, p = 1 / log s := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = -rr s := ⟨_, rfl⟩
    have hRp : R = p - s := by rw [hR, hp]; unfold rr; ring
    have hp0 : 0 < p := by rw [hp]; positivity
    have hsp : s + 0 ≥ 1 + 1 / p := by
      rw [hp, one_div_one_div]; linarith [log_le_sub_one_of_pos (show 0 < s by linarith)]
    have hR0 : 0 ≤ R := by linarith
    have hp1 : 1 < p := by linarith
    have e1 : rr s = -R := by linarith
    rw [e1, ← hp]
    have e2 : 1.4 * p ^ 3 + 2 * p ^ 2 ≤ 2 * p ^ 2 + 4 * p ^ 3 + 2.6 * -R * (s + p ^ 2) := by
      have : (p - s) * (s + p ^ 2) ≤ p ^ 3 := by nlinarith [mul_pos (by linarith : 0 < s) hp0]
      rw [hRp]; linarith
    have e3 : Dt w s * (1.4 * p ^ 3 + 2 * p ^ 2) ≤
        Dt w s * (2 * p ^ 2 + 4 * p ^ 3 + 2.6 * -R * (s + p ^ 2)) := by gcongr
    have e4 : R ^ 2 * (1.3 * R - 2) ≤ Dt w s * (1.4 * p ^ 3 + 2 * p ^ 2) := by
      rcases le_or_gt (1.3 * R) 2 with h | h
      · have : R ^ 2 * (1.3 * R - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
        have : 0 ≤ Dt w s * (1.4 * p ^ 3 + 2 * p ^ 2) := by positivity
        linarith
      have hR1 : R ≤ p - 1 := by
        have : 0 < 1 / p := by positivity
        linarith
      have hp2 : 2.86 ≤ p := by
        have h3 : 1 / p * p = 1 := by field_simp
        have : 2.538 + 1 / p ≤ p := by linarith
        by_contra hcon
        push Not at hcon
        nlinarith
      have hDp : Dt w s ≥ 1 + 1 / p + log p - 2.3304 := by
        have : log p = -log (log s) := by rw [hp, one_div, log_inv]
        unfold Dt; linarith [m_hi W]
      have e5 : R ^ 2 * (1.3 * R - 2) ≤ (p - 1) ^ 2 * (1.3 * (p - 1) - 2) := by gcongr
      refine e5.trans ?_
      rcases le_or_gt p 10 with h4 | h4
      · have h5 : log p ≥ 1.0986 + 1 - 3 / p := by
          have h6 := log_le_sub_one_of_pos (show 0 < 3 / p by positivity)
          rw [log_div (by norm_num) hp0.ne'] at h6
          linarith [log_three_ge]
        have h7 : 0.7682 - 2 / p ≤ Dt w s := by
          have : 1 / p - 3 / p = -(2 / p) := by ring
          linarith
        calc (p - 1) ^ 2 * (1.3 * (p - 1) - 2) ≤ (0.7682 - 2 / p) * (1.4 * p ^ 3 + 2 * p ^ 2) := by
              have e6 : (0.7682 - 2 / p) * (1.4 * p ^ 3 + 2 * p ^ 2) =
                  (0.7682 * p - 2) * (1.4 * p ^ 2 + 2 * p) := by field_simp
              rw [e6]
              nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr h4),
                mul_nonneg (mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr h4)) hp0.le]
          _ ≤ _ := by gcongr
      · have h5 := log_le_log (by norm_num) h4.le
        have h6 := log_ten
        have h7 : 0.97 ≤ Dt w s := by
          have : 0 < 1 / p := by positivity
          linarith
        calc (p - 1) ^ 2 * (1.3 * (p - 1) - 2) ≤ 0.97 * (1.4 * p ^ 3 + 2 * p ^ 2) := by
              nlinarith [pow_pos hp0 2, pow_pos hp0 3]
          _ ≤ _ := by gcongr
    linarith
  have := hm ⟨h1, h2⟩ (right_mem_Ioc.mpr (one_lt_winv W)) h2
  simp only [Dt_crit W, rr_crit W] at this
  linarith

/-- Upper bound for `(t - 1/ln t)² / D` to the right of `t*`. -/
lemma upper_right (W : IsOmega w) (h2 : 1 / w ≤ t) :
    rr t ^ 2 ≤ Dt w t * (4 * t - 2 * (1 / log t) + 2 * (1 / log t) ^ 2) := by
  have h1 := one_lt_winv W
  have hd : ∀ s ∈ Ici (1 / w), HasDerivAt
      (fun s => Dt w s * (4 * s - 2 * (1 / log s) + 2 * (1 / log s) ^ 2) - rr s ^ 2)
      ((2 * rr s ^ 2 + Dt w s * (4 * s + 2 * (1 / log s) ^ 2 - 4 * (1 / log s) ^ 3)) / s) s := by
    intro s hs
    have hs1 := h1.trans_le hs
    have hs0 : s ≠ 0 := by linarith
    have hp := hasDerivAt_p hs1
    have hr := hasDerivAt_rr' hs1
    refine HasDerivAt.congr_deriv (((hasDerivAt_Dt hs1).mul
      ((((hasDerivAt_id s).const_mul 4).sub (hp.const_mul 2)).add ((hp.pow 2).const_mul 2))).sub
        (hr.pow 2)) ?_
    have hl := (log_pos hs1).ne'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, rr, id]
    push_cast
    field_simp
    ring
  have hm : MonotoneOn (fun s => Dt w s * (4 * s - 2 * (1 / log s) + 2 * (1 / log s) ^ 2)
      - rr s ^ 2) (Ici (1 / w)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs' : 1 / w ≤ s := interior_subset hs
    rw [(hd s hs').deriv]
    have hs1 := h1.trans_le hs'
    refine div_nonneg ?_ (by linarith)
    have hD := Dt_nonneg W hs1
    have hl := log_pos hs1
    have h3 := sq_ge_right W hs' (κ := 2 * (1 / w) + 2 * (1 / log s) ^ 2) fun x hx => by
      have hx1 := h1.trans_le hx.1
      have hlx := log_pos hx1
      have : 1 / log s ≤ 1 / log x := one_div_le_one_div_of_le hlx (log_le_log (by linarith) hx.2)
      have : 2 / log x ^ 2 = 2 * (1 / log x) ^ 2 := by field_simp
      rw [this]
      have : 0 < 1 / log s := by positivity
      have := hx.1
      gcongr
    have hp0 : 0 < 1 / log s := by positivity
    have hp1 : 1 / log s ≤ 1 / w := by
      refine one_div_le_one_div_of_le W.pos ?_
      rw [← log_winv W]; exact log_le_log (by linarith) hs'
    have hwi := winv_hi W; have hwl := winv_lo W
    generalize 1 / log s = p at *
    have : 0 ≤ Dt w s * (4 * (1 / w) + 4 * s + 6 * p ^ 2 - 4 * p ^ 3) := by
      apply mul_nonneg hD
      have : p ^ 3 ≤ 1.76323 * p ^ 2 := by
        rw [pow_succ, mul_comm]; gcongr; linarith
      have : p ^ 2 ≤ 1.76323 ^ 2 := by gcongr; linarith
      nlinarith
    nlinarith
  have := hm (mem_Ici.mpr le_rfl) h2 h2
  simp only [Dt_crit W, rr_crit W] at this
  linarith

lemma log_six : 1.79 ≤ log 6 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have := exp_le_of_check (179 / 100) 4 12 6 (by decide +kernel)
  push_cast at this; norm_num at this ⊢; linarith

lemma log_179 : 0.582 ≤ log 1.79 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have := exp_le_of_check (582 / 1000) 4 12 (179 / 100) (by decide +kernel)
  push_cast at this; norm_num at this ⊢; linarith

/-- Lower bound for `(t - 1/ln t)²` for large `t`. -/
lemma lower_far (W : IsOmega w) (h : 6 ≤ t) :
    4 * t - 2 * (1 / log t) + 2 * (1 / log t) ^ 2 ≤ rr t ^ 2 * (3 / Mt t + 1 / Dt w t) := by
  have hl : 1.79 ≤ log t := log_six.trans (log_le_log (by norm_num) h)
  have hll : 0.582 ≤ log (log t) := log_179.trans (log_le_log (by norm_num) hl)
  have hD : 0 < Dt w t := Dt_pos W (by linarith) (by linarith [winv_hi W])
  have hMD := Mt_eq w t
  have hm := m_lo W
  have hM : Mt t = t - log (log t) := rfl
  have hM0 : 0 < Mt t := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / log t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 0.5587 := by
    rw [hp, div_le_iff₀ (by linarith)]; linarith
  have hr : rr t = t - p := by rw [hp]; rfl
  have e1 : 4 / (t - 1.1645) ≤ 3 / Mt t + 1 / Dt w t := by
    have e2 : 4 / (t - 1.1645) ≤ 16 / (3 * Mt t + Dt w t) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    refine e2.trans ?_
    rw [div_add_div _ _ hM0.ne' hD.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Mt t - Dt w t)]
  rw [← hp, hr]
  calc 4 * t - 2 * p + 2 * p ^ 2 ≤ (t - p) ^ 2 * (4 / (t - 1.1645)) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        have : 0 ≤ (t - 6) * (2.329 - 3 * p - p ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith
    _ ≤ _ := by gcongr

/-! ### The factors -/

lemma hasDerivAt_Mt (ht : 1 < t) : HasDerivAt Mt (rr t / t) t := by
  have hl := log_pos ht
  refine HasDerivAt.congr_deriv ((hasDerivAt_id t).sub (hasDerivAt_loglog ht)) ?_
  unfold rr; field_simp

/-- `M³ D t² / (t - 1/ln t)²`, used on `(1, t*)`. -/
def BL (w t : ℝ) : ℝ := Mt t ^ 3 * Dt w t * t ^ 2 / rr t ^ 2
/-- `D / (t² (t - 1/ln t)²)`, used on `(t*, ∞)`. -/
def BR (w t : ℝ) : ℝ := Dt w t / (t ^ 2 * rr t ^ 2)
/-- `M³ D / (t² (t - 1/ln t)²)`, used for large `t`. -/
def BI (w t : ℝ) : ℝ := Mt t ^ 3 * Dt w t / (t ^ 2 * rr t ^ 2)

lemma Mt_ge (W : IsOmega w) (ht : 1 < t) : 2.33 ≤ Mt t := by
  rw [Mt_eq w]; linarith [Dt_nonneg W ht, m_lo W]

lemma hasDerivAt_BL (ht : 1 < t) (hr : rr t ≠ 0) (hM : Mt t ≠ 0) (hD : Dt w t ≠ 0) :
    HasDerivAt (BL w) (Mt t ^ 3 * Dt w t * t / rr t ^ 3 *
      (rr t ^ 2 * (3 / Mt t + 1 / Dt w t) - 2 * (1 / log t) - 2 * (1 / log t) ^ 2)) t := by
  have h0 : t ≠ 0 := by linarith
  have h := (((hasDerivAt_Mt ht).pow 3).mul (hasDerivAt_Dt (w := w) ht)).mul ((hasDerivAt_id t).pow 2)
  have h' := h.div ((hasDerivAt_rr' ht).pow 2) (pow_ne_zero 2 hr)
  refine HasDerivAt.congr_deriv h' ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  push_cast
  have e1 : 1 / log t = t - rr t := by unfold rr; ring
  rw [e1]
  generalize rr t = R at *
  field_simp
  ring

lemma hasDerivAt_BR (ht : 1 < t) (hr : rr t ≠ 0) (hD : Dt w t ≠ 0) :
    HasDerivAt (BR w) (Dt w t / (t ^ 3 * rr t ^ 3) *
      (rr t ^ 2 * (1 / Dt w t) - (4 * t - 2 * (1 / log t) + 2 * (1 / log t) ^ 2))) t := by
  have h0 : t ≠ 0 := by linarith
  have h' := (hasDerivAt_Dt (w := w) ht).div (((hasDerivAt_id t).pow 2).mul
    ((hasDerivAt_rr' ht).pow 2)) (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hr))
  refine HasDerivAt.congr_deriv h' ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  push_cast
  have e1 : 1 / log t = t - rr t := by unfold rr; ring
  rw [e1]
  generalize rr t = R at *
  field_simp
  ring

lemma hasDerivAt_BI (ht : 1 < t) (hr : rr t ≠ 0) (hM : Mt t ≠ 0) (hD : Dt w t ≠ 0) :
    HasDerivAt (BI w) (Mt t ^ 3 * Dt w t / (t ^ 3 * rr t ^ 3) *
      (rr t ^ 2 * (3 / Mt t + 1 / Dt w t) - (4 * t - 2 * (1 / log t) + 2 * (1 / log t) ^ 2))) t := by
  have h0 : t ≠ 0 := by linarith
  have h' := (((hasDerivAt_Mt ht).pow 3).mul (hasDerivAt_Dt (w := w) ht)).div
    (((hasDerivAt_id t).pow 2).mul
      ((hasDerivAt_rr' ht).pow 2)) (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hr))
  refine HasDerivAt.congr_deriv h' ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  push_cast
  have e1 : 1 / log t = t - rr t := by unfold rr; ring
  rw [e1]
  generalize rr t = R at *
  field_simp
  ring

lemma BL_mono (W : IsOmega w) : MonotoneOn (BL w) (Ioo 1 (1 / w)) := by
  have hd : ∀ s ∈ Ioo 1 (1 / w), HasDerivAt (BL w) _ s := fun s hs =>
    hasDerivAt_BL hs.1 (rr_neg W hs.1 hs.2).ne (by linarith [Mt_ge W hs.1]) (Dt_pos W hs.1 hs.2.ne).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' := interior_subset hs
  rw [(hd s hs').deriv]
  have hr := rr_neg W hs'.1 hs'.2
  have hD := Dt_pos W hs'.1 hs'.2.ne
  have hM := Mt_ge W hs'.1
  have h1 := upper_left W hs'.1 hs'.2.le
  have h2 : rr s ^ 2 * (3 / Mt s + 1 / Dt w s) ≤ 2 * (1 / log s) + 2 * (1 / log s) ^ 2 := by
    have h3 : 3 / Mt s ≤ 1.3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : rr s ^ 2 * (1 / Dt w s) ≤ 2 * (1 / log s) + 2 * (1 / log s) ^ 2 - 1.3 * rr s ^ 2 := by
      rw [mul_one_div, div_le_iff₀ hD]; linarith
    have h5 : rr s ^ 2 * (3 / Mt s) ≤ rr s ^ 2 * 1.3 := by gcongr
    linarith
  refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)
  refine div_nonpos_of_nonneg_of_nonpos ?_ ?_
  · have : 0 < s := by linarith [hs'.1]
    positivity
  · nlinarith [sq_nonneg (rr s), mul_self_nonneg (rr s)]

lemma BR_anti (W : IsOmega w) : AntitoneOn (BR w) (Ioi (1 / w)) := by
  have h1 := one_lt_winv W
  have hd : ∀ s ∈ Ioi (1 / w), HasDerivAt (BR w) _ s := fun s hs =>
    hasDerivAt_BR (h1.trans hs) (rr_pos W hs).ne' (Dt_pos W (h1.trans hs) (ne_of_gt hs)).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' : 1 / w < s := interior_subset hs
  rw [(hd s hs').deriv]
  have hr := rr_pos W hs'
  have hD := Dt_pos W (h1.trans hs') hs'.ne'
  have h2 := upper_right W hs'.le
  have h3 : rr s ^ 2 * (1 / Dt w s) ≤ 4 * s - 2 * (1 / log s) + 2 * (1 / log s) ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hD]; linarith
  refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
  have : 0 < s := by linarith
  positivity

lemma BI_mono (W : IsOmega w) : MonotoneOn (BI w) (Ioi 6) := by
  have h1 := one_lt_winv W
  have h6 := winv_hi W
  have hd : ∀ s ∈ Ioi (6 : ℝ), HasDerivAt (BI w) _ s := fun s hs => by
    have hs' : 1 / w < s := by linarith [mem_Ioi.mp hs]
    exact hasDerivAt_BI (h1.trans hs') (rr_pos W hs').ne' (by linarith [Mt_ge W (h1.trans hs')])
      (Dt_pos W (h1.trans hs') (ne_of_gt hs')).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' : 6 < s := interior_subset hs
  have hs2 : 1 / w < s := by linarith
  rw [(hd s hs').deriv]
  have hr := rr_pos W hs2
  have hD := Dt_pos W (h1.trans hs2) hs2.ne'
  have hM := Mt_ge W (h1.trans hs2)
  refine mul_nonneg ?_ (by linarith [lower_far W hs'.le])
  have : 0 < s := by linarith
  positivity

lemma BL_bdd (W : IsOmega w) : ∀ t ∈ Ioo 1 (1 / w), |BL w t| ≤ 100 := by
  have key : ∀ t ∈ Ioo 1 (1 / w), 1.7 ≤ t → BL w t ≤ 100 := by
    intro t ht h
    have hr := rr_neg W ht.1 ht.2
    have hD := Dt_pos W ht.1 ht.2.ne
    have h1 := sq_ge_left W ht.1 ht.2.le (κ := 9.74) fun s hs => kappa_left W (ht.1.trans_le hs.1) hs.2
    have hM : Mt t ≤ 2.4 := by
      have hl : 0.53 ≤ log t := by
        rw [le_log_iff_exp_le (by linarith)]
        have := exp_le_of_check (53 / 100) 4 12 (17 / 10) (by decide +kernel)
        push_cast at this; norm_num at this h ⊢; linarith
      have : -0.6349 ≤ log (log t) := by
        rw [le_log_iff_exp_le (by linarith)]
        refine le_trans ?_ hl
        rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
        have := exp_ge_of_check (6349 / 10000) 4 12 (18868 / 10000) (by decide +kernel)
        push_cast at this; norm_num at this ⊢; linarith
      have := winv_hi W; have := ht.2
      unfold Mt; linarith
    have hM0 := Mt_ge W ht.1
    have hr2 : 0 < rr t ^ 2 := sq_pos_of_neg hr
    unfold BL
    rw [div_le_iff₀ hr2]
    have ht2 : t ≤ 1.764 := by linarith [winv_hi W, ht.2]
    have ht0 : 0 < t := by linarith [ht.1]
    calc Mt t ^ 3 * Dt w t * t ^ 2 ≤ 2.4 ^ 3 * Dt w t * 1.764 ^ 2 := by gcongr
      _ ≤ 100 * rr t ^ 2 := by nlinarith
  intro t ht
  have hnn : 0 ≤ BL w t := by
    have := Dt_nonneg W ht.1; have := Mt_ge W ht.1; unfold BL; positivity
  rw [abs_of_nonneg hnn]
  rcases le_or_gt 1.7 t with h | h
  · exact key t ht h
  · have h2 : (1.7 : ℝ) ∈ Ioo 1 (1 / w) := ⟨by norm_num, by linarith [winv_lo W]⟩
    exact (BL_mono W ht h2 h.le).trans (key _ h2 le_rfl)

lemma BR_bdd (W : IsOmega w) : ∀ t ∈ Ioi (1 / w), |BR w t| ≤ 1 := by
  intro t ht
  have h1 := one_lt_winv W
  have ht1 := h1.trans ht
  have hD := Dt_nonneg W ht1
  have hr := rr_pos W ht
  have h2 := sq_ge_right W (le_of_lt ht) (κ := 1) fun s hs => by
    have : 0 ≤ 2 / log s ^ 2 := by positivity
    linarith [hs.1]
  unfold BR
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg (rr t), one_le_pow₀ ht1.le (n := 2)]

lemma BI_bdd (W : IsOmega w) : ∀ t ∈ Ioi (6 : ℝ), |BI w t| ≤ 1 := by
  intro t ht
  have ht6 : 6 < t := ht
  have h1 := one_lt_winv W
  have hw : 1 / w < t := by linarith [winv_hi W]
  have hD := Dt_nonneg W (h1.trans hw)
  have hM := Mt_ge W (h1.trans hw)
  have hr := rr_pos W hw
  have hl : 1.79 ≤ log t := log_six.trans (log_le_log (by norm_num) ht6.le)
  have hll : 0 ≤ log (log t) := log_nonneg (by linarith)
  have hMt : Mt t ≤ t := by unfold Mt; linarith
  have hDt : Dt w t ≤ t - 2 := by linarith [Mt_eq w t, m_lo W]
  have hrt : t - 1 ≤ rr t := by
    unfold rr
    have : 1 / log t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  unfold BI
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  calc Mt t ^ 3 * Dt w t ≤ t ^ 3 * (t - 2) := by gcongr
    _ ≤ t ^ 2 * (t - 1) ^ 2 := by nlinarith [sq_nonneg t]
    _ ≤ _ := by
      have : 0 ≤ t - 1 := by linarith
      gcongr

end Crisis
