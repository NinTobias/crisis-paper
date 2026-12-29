import Dynamics.SpeedRight

/-!
# Proposition 9 for `b < t < 1`
-/

open Real Set

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t : ℝ}

/-- `U = -f(-t) = c r(t)` for `0 < t < 1`. -/
def phi (c t : ℝ) : ℝ := c * r t

/-- `P = A(U) A(t)`, the logarithmic derivative of `T`. -/
def PP (c t : ℝ) : ℝ := A (phi c t) * A t

namespace Sub

variable (S : Sub w t₀ cs c a b)
include S

lemma b_ge : 0.82576 ≤ b := by
  obtain ⟨a', b', H'⟩ := exists_cycle S.T0 S.hcs.1 S.hcs.2
  have h1 : b' ≤ b := by
    rcases S.hle.lt_or_eq with h | h
    · exact (S.H.anti S.T0 S.hc h H').le
    · subst h; exact (S.H.unique S.T0 S.hc H').2.ge
  refine le_trans ?_ h1
  rw [← S.C.cycle_eq S.W S.T0 S.hcs.1 H']
  have hk := kap_pos S.W
  have hw : 2.33036 ≤ w + 1 / w := by
    have h1 := (w_bounds S.W).1
    have h2 := (w_bounds S.W).2
    have h3 : 1.76322 ≤ 1 / w := by
      rw [le_div_iff₀ S.W.pos]
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by norm_num)
    have : 0.56714 ≤ w := le_trans (by norm_num) h1
    linarith
  have hL : 1.57343 ≤ L cs := by
    apply le_L_of S.hcs.1
    have := exp_le_of_check (157343 / 100000) 4 12 (482317 / 100000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    nlinarith [S.num.hi, exp_pos (157343 / 100000 : ℝ)]
  have h2 : 3.90379 ≤ L (kap w * cs) := by
    rw [L_mul hk S.hcs.1, L_kap S.W]; linarith
  have h3 : 1.02036 ≤ exp (kap w * cs) := by
    have h4 : ((20165 / 1000000 : ℚ) : ℝ) ≤ kap w * cs := by
      calc ((20165 / 1000000 : ℚ) : ℝ) ≤ 0.09726 * 0.20733142 := by push_cast; norm_num
        _ ≤ _ := by have := kap_lo S.W; have := S.num.lo; gcongr
    refine le_trans ?_ (exp_le_exp.mpr h4)
    have := exp_ge_of_check (20165 / 1000000) 1 6 (102036 / 100000) (by decide +kernel)
    push_cast at this ⊢; norm_num at this ⊢; linarith
  unfold beta
  calc (0.82576 : ℝ) ≤ 0.20733142 * 1.02036 * 3.90379 := by norm_num
    _ ≤ _ := by have := S.num.lo; gcongr

lemma cs_eq : ∃ s, 0 ≤ s ∧ c = cs * exp (-s) ∧ L c = L cs + s := by
  refine ⟨L c - L cs, ?_, ?_, by ring⟩
  · have : L cs ≤ L c := neg_le_neg (log_le_log S.hc S.hle)
    linarith
  · rw [show -(L c - L cs) = log c - log cs by unfold L; ring, exp_sub, exp_log S.hc,
      exp_log S.hcs.1]
    have := S.hcs.1; field_simp

/-- `ln (1/c) ≤ ln (1/L(b))`. -/
lemma L_b_le : L b ≤ c := by
  have hb := S.b_ge
  have hb0 : 0 < b := by linarith
  have hLb := L_pos hb0 S.H.b_lt_one
  have ha := S.H.a_pos
  have h1 : L a = b * exp a / c := by
    have := S.H.eq_b; unfold r at this
    rw [← this]
    have := S.hc
    field_simp
    rw [mul_assoc, ← exp_add]; simp
  have h2 : a = c * exp (-b) * L b := by
    have := S.H.eq_a; unfold r at this; rw [← this]; ring
  have h3 : L a = L c + b + L (L b) := by
    conv_lhs => rw [h2]
    rw [L_mul (mul_pos S.hc (exp_pos _)) hLb, L_mul S.hc (exp_pos _), L_exp_neg]
  obtain ⟨s, hs0, hs, hs'⟩ := S.cs_eq
  have h4 : b * exp a / c ≥ 0.82576 * (1 + s) / 0.20733143 + (b - 0.82576) := by
    have e1 : b / c ≤ b * exp a / c := by
      have := S.hc
      gcongr
      exact le_mul_of_one_le_right hb0.le (one_le_exp ha.le)
    have e2 : (1 + s) / 0.20733143 ≤ 1 / c := by
      have hc := S.hc
      rw [div_le_div_iff₀ (by norm_num) hc, hs]
      have e3 : (1 + s) * exp (-s) ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith [add_one_le_exp s]
      have := S.num.hi
      calc (1 + s) * (cs * exp (-s)) = cs * ((1 + s) * exp (-s)) := by ring
        _ ≤ cs * 1 := by have := S.hcs.1; gcongr
        _ ≤ _ := by linarith
    have e4 : 1 ≤ 1 / c := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) e2
    have e5 : b / c = 0.82576 * (1 / c) + (b - 0.82576) * (1 / c) := by ring
    have e6 : (b - 0.82576) * 1 ≤ (b - 0.82576) * (1 / c) := by gcongr
    have e7 : 0.82576 * ((1 + s) / 0.20733143) ≤ 0.82576 * (1 / c) := by gcongr
    have e8 : 0.82576 * (1 + s) / 0.20733143 = 0.82576 * ((1 + s) / 0.20733143) := by ring
    linarith
  have hLcs := (L_cs S.num).2
  have h5 : L c ≤ L (L b) := by
    have e : 0.82576 * (1 + s) / 0.20733143 ≥ 3.982 * (1 + s) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]; nlinarith
    have hb1 := S.H.b_lt_one
    linarith
  unfold L at h5
  have : log (-log b) ≤ log c := by linarith
  exact (log_le_log_iff hLb S.hc).mp this

lemma L_b_lt : L b ≤ 0.19153 := by
  have hb := S.b_ge
  apply L_le_of (by linarith)
  have := exp_ge_of_check (19153 / 100000) 1 8 (121110 / 100000) (by decide +kernel)
  push_cast at this; norm_num at this ⊢
  nlinarith

lemma a_lt : a ≤ 0.022 := by
  have hb := S.b_ge
  have h1 : exp (-b) ≤ 0.55 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp b]
  rw [← S.H.eq_a]; unfold r
  have hL := S.L_b_lt
  have := L_pos (by linarith) S.H.b_lt_one
  calc c * (exp (-b) * L b) ≤ 0.20733143 * (0.55 * 0.19153) := by
        have := S.hc; have := S.hle; have := S.num.hi
        gcongr; linarith
    _ ≤ _ := by norm_num

end Sub

/-- Facts at a point `t ∈ [b, 1)`. -/
structure Pt (c b t : ℝ) : Prop where
  t_ge : b ≤ t
  t_lt : t < 1
  t0 : 0.82576 ≤ t
  Lt : 0 < L t
  Lt' : L t ≤ 0.19153
  U0 : 0 < phi c t
  U1 : phi c t ≤ 0.022
  Lam : L (phi c t) = L c + t + L (L t)
  Lc : L c ≤ L (L t)

lemma Sub.pt (S : Sub w t₀ cs c a b) (h1 : b ≤ t) (h2 : t < 1) : Pt c b t := by
  have hb := S.b_ge
  have h0 : 0 < t := by linarith
  have hLt := L_pos h0 h2
  have hLb : L t ≤ L b := neg_le_neg (log_le_log (by linarith) h1)
  refine ⟨h1, h2, hb.trans h1, hLt, hLb.trans S.L_b_lt, mul_pos S.hc (r_pos h0 h2), ?_, ?_, ?_⟩
  · refine le_trans ?_ S.a_lt
    rw [← S.H.eq_a]
    rcases h1.lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (r_strictAnti (by linarith) h h2).le S.hc.le
    · rw [h]; exact le_rfl
  · unfold phi r
    rw [L_mul S.hc (mul_pos (exp_pos _) hLt), L_mul (exp_pos _) hLt, L_exp_neg]; ring
  · exact neg_le_neg (log_le_log hLt (hLb.trans S.L_b_le))

namespace Pt

variable (Q : Pt c b t)
include Q

lemma t_pos : 0 < t := by linarith [Q.t0]
lemma U_lt : phi c t < 1 := by linarith [Q.U1]
lemma LU : 3.5 ≤ L (phi c t) := by
  apply le_L_of Q.U0
  have := exp_le_of_check (35 / 10) 8 10 (332 / 10) (by decide +kernel)
  push_cast at this; norm_num at this ⊢
  nlinarith [Q.U0, Q.U1, exp_pos (7 / 2 : ℝ)]

lemma hasDerivAt_phi : HasDerivAt (phi c) (-(phi c t * A t / t)) t := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_r Q.t_pos Q.t_lt).const_mul c) ?_
  unfold phi; ring

lemma hasDerivAt_phi2 : HasDerivAt (fun t => phi c (phi c t)) (phi c (phi c t) * PP c t / t) t := by
  have h1 : HasDerivAt (phi c) (-(phi c (phi c t) * A (phi c t) / phi c t)) (phi c t) := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_r Q.U0 Q.U_lt).const_mul c) ?_
    unfold phi; ring
  refine HasDerivAt.congr_deriv (h1.comp t Q.hasDerivAt_phi) ?_
  have := Q.U0.ne'; have := Q.t_pos.ne'
  unfold PP; field_simp

lemma hasDerivAt_PP : HasDerivAt (PP c)
    ((A (phi c t) * E t - E (phi c t) * A t ^ 2) / t) t := by
  have h1 := (hasDerivAt_A Q.U0 Q.U_lt).comp t Q.hasDerivAt_phi
  refine HasDerivAt.congr_deriv (h1.mul (hasDerivAt_A Q.t_pos Q.t_lt)) ?_
  have := Q.U0.ne'; have := Q.t_pos.ne'
  simp only [Function.comp]; field_simp; ring

lemma PP_deriv_nonneg : 0 ≤ (A (phi c t) * E t - E (phi c t) * A t ^ 2) / t := by
  have h0 := Q.t_pos
  have hU := Q.U0
  have hUL := Q.LU
  apply div_nonneg _ h0.le
  set U := phi c t
  set l := L U with hl
  have hl0 : 0 < l := by linarith
  have e1 : U * l ≤ 0.3 := by
    have h1 : l ≤ 2 * (1 / √U - 1) := by
      have h2 := log_le_sub_one_of_pos (show 0 < 1 / √U by positivity)
      rw [one_div, log_inv, log_sqrt hU.le] at h2
      rw [one_div]
      have : l = -log U := rfl
      linarith
    have h3 : √U ≤ 0.15 := by
      rw [sqrt_le_left (by norm_num)]; linarith [Q.U1]
    calc U * l ≤ U * (2 * (1 / √U - 1)) := by gcongr
      _ = 2 * √U - 2 * U := by
        have h4 := sq_sqrt hU.le
        have h5 : √U ≠ 0 := (sqrt_pos.mpr hU).ne'
        field_simp; nlinarith
      _ ≤ _ := by linarith
  have e2 : 1 / l ≤ 0.29 := by rw [div_le_iff₀ hl0]; linarith
  have e3 : E U ≤ A U * 0.6 := by
    have h1 : E U ≤ A U * (U * l + 1 / l) := by
      unfold E A
      have : (U + 1 / l) * (U * l + 1 / l) = U ^ 2 * l + U / l + U + 1 / l ^ 2 := by
        field_simp; ring
      rw [← hl, this]
      have : 0 ≤ U ^ 2 * l + U / l := by positivity
      linarith
    exact h1.trans (by
      have := A_pos hU Q.U_lt
      gcongr; linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / L t := ⟨_, rfl⟩
  have hZ5 : 5 ≤ Z := by
    rw [hZ, le_div_iff₀ Q.Lt]; linarith [Q.Lt']
  have eE : E t = t + Z ^ 2 := by unfold E; rw [hZ]; ring
  have eA : A t = t + Z := by unfold A; rw [hZ]
  have e4 : 0.6 * (t + Z) ^ 2 ≤ t + Z ^ 2 := by
    have := Q.t_lt
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr this.le), mul_nonneg (sub_nonneg.mpr hZ5)
      (sub_nonneg.mpr this.le)]
  rw [eE, eA]
  have hA := A_pos hU Q.U_lt
  have : E U * (t + Z) ^ 2 ≤ A U * 0.6 * (t + Z) ^ 2 := by gcongr
  have : A U * (0.6 * (t + Z) ^ 2) ≤ A U * (t + Z ^ 2) := by gcongr
  linarith

end Pt

namespace Sub
variable (S : Sub w t₀ cs c a b)
include S

lemma phi_b : phi c b = a := S.H.eq_a
lemma phi_phi_b : phi c (phi c b) = b := by rw [S.phi_b]; exact S.H.eq_b

lemma one_lt_PP_b : 1 < PP c b := by
  unfold PP; rw [S.phi_b]
  have := S.H.around S.T0
  exact multiplier_gt_one S.H.a_pos this.1 this.2 S.H.b_lt_one S.T0.A_eq S.H.h_eq

lemma PP_mono : MonotoneOn (PP c) (Ico b 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico b 1)
    (fun s hs => (S.pt hs.1 hs.2).hasDerivAt_PP.continuousAt.continuousWithinAt)
    (fun s hs => ?_) (fun s hs => ?_)
  · have := interior_subset hs
    exact (S.pt this.1 this.2).hasDerivAt_PP.differentiableAt.differentiableWithinAt
  · have := interior_subset hs
    rw [(S.pt this.1 this.2).hasDerivAt_PP.deriv]
    exact (S.pt this.1 this.2).PP_deriv_nonneg

lemma one_lt_PP (h1 : b ≤ t) (h2 : t < 1) : 1 < PP c t :=
  S.one_lt_PP_b.trans_le (S.PP_mono ⟨le_rfl, S.H.b_lt_one⟩ ⟨h1, h2⟩ h1)

lemma le_phi2 (h1 : b ≤ t) (h2 : t < 1) : t ≤ phi c (phi c t) := by
  have hb0 : 0 < b := by linarith [S.b_ge]
  have hd : ∀ s ∈ Ico b 1, HasDerivAt (fun s => phi c (phi c s) / s)
      (phi c (phi c s) * (PP c s - 1) / s ^ 2) s := by
    intro s hs
    have Q := S.pt hs.1 hs.2
    refine HasDerivAt.congr_deriv (Q.hasDerivAt_phi2.div (hasDerivAt_id s) Q.t_pos.ne') ?_
    have := Q.t_pos.ne'
    field_simp
  have hm : MonotoneOn (fun s => phi c (phi c s) / s) (Ico b 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico b 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have Q := S.pt hs'.1 hs'.2
    have := S.one_lt_PP hs'.1 hs'.2
    have : 0 < phi c (phi c s) := mul_pos S.hc (r_pos Q.U0 Q.U_lt)
    have : 0 ≤ PP c s - 1 := by linarith
    positivity
  have := hm ⟨le_rfl, S.H.b_lt_one⟩ ⟨h1, h2⟩ h1
  simp only [S.phi_phi_b, div_self hb0.ne'] at this
  rwa [one_le_div (by linarith)] at this

/-- The key estimate, from `ineq2`. -/
lemma key_left (h1 : b ≤ t) (h2 : t < 1) :
    1.04 * phi c (phi c t) * (4 * phi c (phi c t) - 3 * t) ≤ PP c t * t ^ 2 := by
  have Q := S.pt h1 h2
  have hτt := S.le_phi2 h1 h2
  have h0 := Q.t_pos
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / L t := ⟨_, rfl⟩
  have hZ5 : 5.22 < Z := by
    rw [hZ, lt_div_iff₀ Q.Lt]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left Q.Lt' (by norm_num)) (by norm_num)
  have h3 := ineq2 hZ5
  unfold Ineq2 at h3
  have e1 : exp (-(1 / Z)) = t := by
    rw [hZ, one_div_one_div]; unfold L; rw [neg_neg, exp_log h0]
  have e2 : log Z = L (L t) := by rw [hZ, one_div, log_inv]; rfl
  rw [e1] at h3
  have hz0 : 0 ≤ log Z := log_nonneg (by linarith)
  have hΛ : L (phi c t) ≤ 1 + 2 * log Z := by
    rw [Q.Lam, e2]; linarith [Q.Lc]
  have hL0 : 0 < L (phi c t) := by linarith [Q.LU]
  have hP : (t + Z) / (1 + 2 * log Z) ≤ PP c t := by
    have e3 : A t = t + Z := by unfold A; rw [hZ]
    have e4 : 1 / (1 + 2 * log Z) ≤ A (phi c t) := by
      have : 1 / (1 + 2 * log Z) ≤ 1 / L (phi c t) := one_div_le_one_div_of_le hL0 hΛ
      unfold A; linarith [Q.U0]
    unfold PP; rw [e3]
    calc (t + Z) / (1 + 2 * log Z) = 1 / (1 + 2 * log Z) * (t + Z) := by ring
      _ ≤ _ := by gcongr
  have hτ : phi c (phi c t) ≤ 0.20734 * (2.5736 + log Z) := by
    obtain ⟨s, hs0, hs, hs'⟩ := S.cs_eq
    have hcs := S.hcs.1
    have hLcs := L_cs S.num
    calc phi c (phi c t) = c * (exp (-phi c t) * L (phi c t)) := rfl
      _ ≤ c * (1 * L (phi c t)) := by
          have := S.hc
          have : exp (-phi c t) ≤ 1 := exp_le_one_iff.mpr (by linarith [Q.U0])
          gcongr
      _ ≤ c * (1 * (L c + 1 + log Z)) := by
          have := S.hc
          gcongr; rw [Q.Lam, e2]; linarith
      _ = cs * (exp (-s) * ((L cs + 1 + log Z) + s)) := by rw [hs', hs]; ring
      _ ≤ cs * (L cs + 1 + log Z) := by
          have := exp_neg_mul_le (show 1 ≤ L cs + 1 + log Z by linarith) hs0
          gcongr
      _ ≤ 0.20734 * (2.5736 + log Z) := by
          have := S.num.hi
          gcongr <;> linarith
  have hτ0 : 0 < phi c (phi c t) := by linarith
  have hpos : 0 < 1 + 2 * log Z := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (sq_nonneg t))
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine le_trans ?_ (h3.trans_eq (by ring))
  have : 0 ≤ 4 * phi c (phi c t) - 3 * t := by linarith
  gcongr

/-- **Proposition 9, `b < t < 1`.** -/
theorem speed_left (h1 : b ≤ t) (h2 : t < 1) :
    1.04 * (phi c (phi c t) * (phi c (phi c t) - b)) ≤ PP c t ^ 2 * (t * (t - b)) := by
  have hb0 : 0 < b := by linarith [S.b_ge]
  have hd : ∀ s ∈ Ico b 1, HasDerivAt
      (fun s => (phi c (phi c s) * PP c s) ^ 2 * (s * (s - b)) -
        1.04 * (phi c (phi c s) ^ 3 * (phi c (phi c s) - b)))
      (2 * (phi c (phi c s) * PP c s) * (phi c (phi c s) * PP c s / s * PP c s +
        phi c (phi c s) * ((A (phi c s) * E s - E (phi c s) * A s ^ 2) / s)) * (s * (s - b)) +
        (phi c (phi c s) * PP c s) ^ 2 * (2 * s - b) -
        1.04 * ((4 * phi c (phi c s) ^ 3 - 3 * b * phi c (phi c s) ^ 2) *
          (phi c (phi c s) * PP c s / s))) s := by
    intro s hs
    have Q := S.pt hs.1 hs.2
    have d1 := Q.hasDerivAt_phi2
    have d2 := (d1.mul Q.hasDerivAt_PP).pow 2
    have d3 := (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const b)
    have d4 := (d1.pow 3).mul (d1.sub_const b)
    refine HasDerivAt.congr_deriv ((d2.mul d3).sub (d4.const_mul 1.04)) ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply]; push_cast; ring
  have hm : MonotoneOn (fun s => (phi c (phi c s) * PP c s) ^ 2 * (s * (s - b)) -
        1.04 * (phi c (phi c s) ^ 3 * (phi c (phi c s) - b))) (Ico b 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico b 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have Q := S.pt hs'.1 hs'.2
    have k1 := S.key_left hs'.1 hs'.2
    have k2 := S.one_lt_PP hs'.1 hs'.2
    have k3 := S.le_phi2 hs'.1 hs'.2
    have k4 := Q.PP_deriv_nonneg
    have hs0 := Q.t_pos
    have hsb : 0 ≤ s - b := by linarith [hs'.1]
    generalize (A (phi c s) * E s - E (phi c s) * A s ^ 2) / s = P' at *
    generalize PP c s = P at *
    generalize phi c (phi c s) = τ at *
    have hτ : 0 < τ := by linarith
    have hP : 0 < P := by linarith
    have e1 : 1.04 * τ * (4 * τ - 3 * b) ≤ P * s * (4 * s - 3 * b) := by
      have e2 : s * (4 * τ - 3 * b) ≤ (4 * τ - 3 * s) * (4 * s - 3 * b) := by
        nlinarith [mul_nonneg hsb (sub_nonneg.mpr k3)]
      have e3 : 1.04 * τ * (s * (4 * τ - 3 * b)) ≤ P * s ^ 2 * (4 * s - 3 * b) :=
        calc 1.04 * τ * (s * (4 * τ - 3 * b)) ≤ 1.04 * τ * ((4 * τ - 3 * s) * (4 * s - 3 * b)) := by
              gcongr
          _ = 1.04 * τ * (4 * τ - 3 * s) * (4 * s - 3 * b) := by ring
          _ ≤ _ := by
              have : 0 ≤ 4 * s - 3 * b := by linarith
              gcongr
      nlinarith
    have e4 : 0 ≤ τ ^ 2 * P / s *
        (2 * P ^ 2 * s * (s - b) + P * s * (2 * s - b) - 1.04 * τ * (4 * τ - 3 * b)) := by
      apply mul_nonneg (by positivity)
      have : P * s * (s - b) ≤ P ^ 2 * s * (s - b) := by
        have : P ≤ P ^ 2 := by nlinarith
        gcongr
      nlinarith
    have e5 : 0 ≤ 2 * (τ * P) * (τ * P') * (s * (s - b)) := by positivity
    calc (0 : ℝ) ≤ _ + _ := add_nonneg e4 e5
      _ = _ := by field_simp; ring
  have h3 := hm ⟨le_rfl, S.H.b_lt_one⟩ ⟨h1, h2⟩ h1
  simp only [S.phi_phi_b, sub_self, mul_zero] at h3
  have hτ : 0 < phi c (phi c t) := by linarith [S.le_phi2 h1 h2]
  have h4 : phi c (phi c t) ^ 2 * (1.04 * (phi c (phi c t) * (phi c (phi c t) - b))) ≤
      phi c (phi c t) ^ 2 * (PP c t ^ 2 * (t * (t - b))) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

end Sub

end Crisis
