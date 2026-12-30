module

public import Dynamics.SpeedRight

/-!
# Proposition 9 for `b < t < 1`
-/

@[expose] public section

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
structure Pt (c t : ℝ) : Prop where
  t_lt : t < 1
  t0 : 0.82576 ≤ t
  Lt : 0 < L t
  Lt' : L t ≤ 0.19153
  U0 : 0 < phi c t
  U1 : phi c t ≤ 0.022
  Lam : L (phi c t) = L c + t + L (L t)

lemma Sub.pt (S : Sub w t₀ cs c a b) (h1 : b ≤ t) (h2 : t < 1) : Pt c t := by
  have hb := S.b_ge
  have h0 : 0 < t := by linarith
  have hLt := L_pos h0 h2
  have hLb : L t ≤ L b := neg_le_neg (log_le_log (by linarith) h1)
  refine ⟨h2, hb.trans h1, hLt, hLb.trans S.L_b_lt, mul_pos S.hc (r_pos h0 h2), ?_, ?_⟩
  · refine le_trans ?_ S.a_lt
    rw [← S.H.eq_a]
    rcases h1.lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (r_strictAnti (by linarith) h h2).le S.hc.le
    · rw [h]; exact le_rfl
  · unfold phi r
    rw [L_mul S.hc (mul_pos (exp_pos _) hLt), L_mul (exp_pos _) hLt, L_exp_neg]; ring

namespace Pt

variable (Q : Pt c t)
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

lemma ratio_mono : MonotoneOn (fun s => phi c (phi c s) / s) (Ico b 1) := by
  have hd : ∀ s ∈ Ico b 1, HasDerivAt (fun s => phi c (phi c s) / s)
      (phi c (phi c s) * (PP c s - 1) / s ^ 2) s := by
    intro s hs
    have Q := S.pt hs.1 hs.2
    refine HasDerivAt.congr_deriv (Q.hasDerivAt_phi2.div (hasDerivAt_id s) Q.t_pos.ne') ?_
    have := Q.t_pos.ne'
    field_simp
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

lemma le_phi2 (h1 : b ≤ t) (h2 : t < 1) : t ≤ phi c (phi c t) := by
  have hb0 : 0 < b := by linarith [S.b_ge]
  have := S.ratio_mono ⟨le_rfl, S.H.b_lt_one⟩ ⟨h1, h2⟩ h1
  simp only [S.phi_phi_b, div_self hb0.ne'] at this
  rwa [one_le_div (by linarith)] at this

/-- `T` is convex on this branch, so it lies below its tangent: `τ(t) - b ≤ (t - b) τ'(t)`. -/
lemma sub_le_tangent (h1 : b < t) (h2 : t < 1) :
    phi c (phi c t) - b ≤ phi c (phi c t) * PP c t / t * (t - b) := by
  have hb0 : 0 < b := by linarith [S.b_ge]
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope (fun s => phi c (phi c s))
    (fun s => phi c (phi c s) * PP c s / s) h1
    (fun s hs => (S.pt hs.1 (hs.2.trans_lt h2)).hasDerivAt_phi2.continuousAt.continuousWithinAt)
    (fun s hs => (S.pt hs.1.le (hs.2.trans h2)).hasDerivAt_phi2)
  simp only [S.phi_phi_b] at e
  rw [eq_div_iff (by linarith)] at e
  rw [← e]
  have hs1 : s ∈ Ico b 1 := ⟨hs.1.le, hs.2.trans h2⟩
  have ht1 : t ∈ Ico b 1 := ⟨h1.le, h2⟩
  have k1 := S.ratio_mono hs1 ht1 hs.2.le
  have k2 := S.PP_mono hs1 ht1 hs.2.le
  have k3 := S.one_lt_PP hs1.1 hs1.2
  have k4 : 0 ≤ phi c (phi c t) / t := by
    have := S.le_phi2 h1.le h2; have : 0 < t := by linarith
    apply div_nonneg <;> linarith
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc phi c (phi c s) * PP c s / s = phi c (phi c s) / s * PP c s := by ring
    _ ≤ phi c (phi c t) / t * PP c t := mul_le_mul k1 k2 (by linarith) k4
    _ = _ := by ring

/-- The estimate in one variable. -/
lemma key_left (h1 : b ≤ t) (h2 : t < 1) :
    1.2 * phi c (phi c t) ^ 2 ≤ PP c t * t ^ 2 := by
  have Q := S.pt h1 h2
  have h0 := Q.t_pos
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / L t := ⟨_, rfl⟩
  have hZ5 : 5.22 ≤ Z := by
    rw [hZ, le_div_iff₀ Q.Lt]
    exact (mul_le_mul_of_nonneg_left Q.Lt' (by norm_num)).trans (by norm_num)
  have hZ0 : 0 < Z := by linarith
  have e2 : log Z = L (L t) := by rw [hZ, one_div, log_inv]; rfl
  -- `z = 5.22 e^s` with `s ≥ 0`
  obtain ⟨s, hs⟩ : ∃ s, s = log (Z / 5.22) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hs1 : log Z ≤ 1.6525 + s := by
    have : log 5.22 ≤ 1.6525 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := exp_ge_of_check (16525 / 10000) 4 10 (522 / 100) (by decide +kernel)
      push_cast at this; norm_num at this ⊢; linarith
    rw [hs, log_div hZ0.ne' (by norm_num)]; linarith
  have hZs : 5.22 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) ≤ Z := by
    have : exp s = Z / 5.22 := by rw [hs, exp_log (by positivity)]
    have h3 := exp_quartic hs0
    rw [this, le_div_iff₀ (by norm_num)] at h3; linarith
  have hz0 : 0 ≤ log Z := log_nonneg (by linarith)
  have hL0 : 0 < L (phi c t) := by linarith [Q.LU]
  -- the bound for `c² Λ³`
  have hΛ : c ^ 2 * L (phi c t) ^ 3 ≤ 0.0429864 * (4.226 + s) ^ 3 := by
    obtain ⟨r, hr0, hr, hr'⟩ := S.cs_eq
    have hcs := S.hcs.1
    have hLcs := L_cs S.num
    have h3 : L (phi c t) ≤ L cs + 1 + log Z + r := by rw [Q.Lam, e2]; linarith
    calc c ^ 2 * L (phi c t) ^ 3 ≤ c ^ 2 * (L cs + 1 + log Z + r) ^ 3 := by gcongr
      _ = cs ^ 2 * (exp (-r) ^ 2 * (L cs + 1 + log Z + r) ^ 3) := by rw [hr]; ring
      _ ≤ cs ^ 2 * (L cs + 1 + log Z) ^ 3 := by
          have := exp_neg_sq_mul_le (show 3 / 2 ≤ L cs + 1 + log Z by linarith) hr0
          gcongr
      _ ≤ 0.20733143 ^ 2 * (4.226 + s) ^ 3 := by
          have := S.num.hi
          have : 0 ≤ L cs + 1 + log Z := by linarith
          exact mul_le_mul (by gcongr) (pow_le_pow_left₀ this (by linarith) 3) (by positivity)
            (by positivity)
      _ ≤ _ := by gcongr; norm_num
  have hpoly : 1.2 * (0.0429864 * (4.226 + s) ^ 3) ≤ 0.82576 ^ 2 * (0.82576 + Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hZs _) (by norm_num))
    ring_nf
    have := pow_nonneg hs0 2; have := pow_nonneg hs0 3; have := pow_nonneg hs0 4
    linarith
  have hP : (t + Z) / L (phi c t) ≤ PP c t := by
    have e3 : A t = t + Z := by unfold A; rw [hZ]
    unfold PP; rw [e3, div_eq_mul_one_div, mul_comm]
    have : 1 / L (phi c t) ≤ A (phi c t) := by unfold A; linarith [Q.U0]
    gcongr
  have hτ : phi c (phi c t) ≤ c * L (phi c t) := by
    have h3 : exp (-phi c t) ≤ 1 := exp_le_one_iff.mpr (by linarith [Q.U0])
    calc phi c (phi c t) = c * (exp (-phi c t) * L (phi c t)) := rfl
      _ ≤ c * (1 * L (phi c t)) := by have := S.hc; gcongr
      _ = _ := by ring
  have hτ0 : 0 ≤ phi c (phi c t) := h0.le.trans (S.le_phi2 h1 h2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (sq_nonneg t))
  rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
  calc 1.2 * phi c (phi c t) ^ 2 * L (phi c t)
      ≤ 1.2 * (c * L (phi c t)) ^ 2 * L (phi c t) := by gcongr
    _ = 1.2 * (c ^ 2 * L (phi c t) ^ 3) := by ring
    _ ≤ 1.2 * (0.0429864 * (4.226 + s) ^ 3) := by gcongr
    _ ≤ 0.82576 ^ 2 * (0.82576 + Z) := hpoly
    _ ≤ t ^ 2 * (t + Z) := by have := Q.t0; gcongr
    _ = (t + Z) * t ^ 2 := by ring

/-- **Proposition 9, `b < t < 1`.** -/
theorem speed_left (h1 : b ≤ t) (h2 : t < 1) :
    1.2 * (phi c (phi c t) * (phi c (phi c t) - b)) ≤ PP c t ^ 2 * (t * (t - b)) := by
  rcases h1.eq_or_lt with rfl | h
  · rw [S.phi_phi_b]; simp
  have h0 : 0 < t := by linarith [S.b_ge]
  have k1 := S.sub_le_tangent h h2
  have k2 := S.key_left h1 h2
  have k3 := S.one_lt_PP h1 h2
  have k4 := S.le_phi2 h1 h2
  generalize phi c (phi c t) = τ at *
  generalize PP c t = P at *
  have hP : 0 < P := by linarith
  have hτ : 0 < τ := by linarith
  have hb : 0 < t - b := by linarith
  calc 1.2 * (τ * (τ - b)) ≤ 1.2 * (τ * (τ * P / t * (t - b))) := by gcongr
    _ = 1.2 * τ ^ 2 * (P * (t - b) / t) := by ring
    _ ≤ P * t ^ 2 * (P * (t - b) / t) := by gcongr
    _ = P ^ 2 * (t * (t - b)) := by field_simp

end Sub

end Crisis
