module

public import Dynamics.Coordinates
public import Dynamics.Holes

/-!
# The system of three branches for `0 < c ≤ c*`
-/

@[expose] public section

open Real Set Transfer Filter Topology

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- `|T(x)|` for `x = -t`. -/
def Tm (c t : ℝ) : ℝ := -f c (f c (-t))

/-- Its derivative. -/
def Tm' (w c t : ℝ) : ℝ :=
  if t < 1 then phi c (phi c t) * PP c t / t
  else tau w c t * (rr t / t) * (1 / Lam w c t - uu c t)

/-- The weight in the variable `t`. -/
def gt (w c b t : ℝ) : ℝ := if t < 1 then gL c b t else gR w c b t

lemma Tm_gt (i : Idx w t₀ cs cm) (ht : 1 < t) : Tm i.c t = tau w i.c t := by
  unfold Tm; rw [T_neg_gt i ht, neg_neg]

lemma Tm_lt (i : Idx w t₀ cs cm) (t : ℝ) : Tm i.c t = phi i.c (phi i.c t) := by
  unfold Tm; rw [T_neg_lt i, neg_neg]

lemma hasDerivAt_uu (ht : 1 < t) : HasDerivAt (uu c) (-(uu c t * (rr t / t))) t := by
  have hl := log_pos ht
  have h1 : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
  refine HasDerivAt.congr_deriv ((h1.const_mul c).mul (hasDerivAt_log (by linarith))) ?_
  unfold uu rr; field_simp; ring

lemma hasDerivAt_tau (i : Idx w t₀ cs cm) (ht : 1 < t) :
    HasDerivAt (tau w i.c) (tau w i.c t * (rr t / t) * (1 / Lam w i.c t - uu i.c t)) t := by
  have hL : Lam w i.c t ≠ 0 := by linarith [i.Lam_ge ht]
  refine HasDerivAt.congr_deriv (((hasDerivAt_uu ht).exp.const_mul i.c).mul
    ((hasDerivAt_Dt (w := w) ht).const_add (L (kap w * i.c)))) ?_
  unfold tau Lam at *
  generalize L (kap w * i.c) + Dt w t = l at *
  field_simp; ring

lemma hasDerivAt_Tm_gt (i : Idx w t₀ cs cm) (ht : 1 < t) : HasDerivAt (Tm i.c) (Tm' w i.c t) t := by
  rw [Tm', ite_eq_right (not_lt.mpr ht.le)]
  refine (hasDerivAt_tau i ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using Tm_gt i hs

lemma hasDerivAt_Tm_lt (i : Idx w t₀ cs cm) (h1 : i.b ≤ t) (h2 : t < 1) :
    HasDerivAt (Tm i.c) (Tm' w i.c t) t := by
  rw [Tm', ite_eq_left h2]
  refine (i.sub.pt h1 h2).hasDerivAt_phi2.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => Tm_lt i s

lemma q_pos (i : Idx w t₀ cs cm) (ht : 1 < t) : 0 < 1 / Lam w i.c t - uu i.c t := by
  have h1 := i.Lam_ge ht; have h2 := i.uL ht
  have : 1 / Lam w i.c t - uu i.c t = (1 - uu i.c t * Lam w i.c t) / Lam w i.c t := by field_simp
  rw [this]; apply div_pos <;> linarith

lemma tau_strict (i : Idx w t₀ cs cm) : StrictMonoOn (tau w i.c) (Ici (1 / w)) := by
  have W := i.sub.W
  have h1 := one_lt_winv W
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun s hs => (hasDerivAt_tau i (h1.trans_le hs)).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  have hs1 : 1 < s := h1.trans hs
  rw [(hasDerivAt_tau i hs1).deriv]
  have := i.tau_pos hs1; have := rr_pos W hs; have := q_pos i hs1
  have : 0 < s := by linarith
  positivity

lemma tau_strict' (i : Idx w t₀ cs cm) : StrictAntiOn (tau w i.c) (Ioc 1 (1 / w)) := by
  have W := i.sub.W
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun s hs => (hasDerivAt_tau i hs.1).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ioc] at hs
  rw [(hasDerivAt_tau i hs.1).deriv]
  have := i.tau_pos hs.1; have h2 := rr_neg W hs.1 hs.2; have := q_pos i hs.1
  have h3 : 0 < s := by linarith [hs.1]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (i.tau_pos hs.1) (div_neg_of_neg_of_pos h2 h3)) this

lemma tau_crit (i : Idx w t₀ cs cm) : tau w i.c (1 / w) = beta w i.c := by
  have W := i.sub.W
  unfold tau Lam beta
  rw [uu_eq W (one_lt_winv W), Dt_crit W, neg_zero, exp_zero, mul_one, add_zero]

/-- The end points of the hole. -/
lemma exists_ends (i : Idx w t₀ cs cm) : ∃ t₁ t₂ : ℝ, 1 < t₁ ∧ t₁ ≤ 1 / w ∧ 1 / w ≤ t₂ ∧
    tau w i.c t₁ = i.b ∧ tau w i.c t₂ = i.b ∧ OL i = Ioo 1 t₁ ∧ OR i = Ioi t₂ := by
  have W := i.sub.W
  have h0 := one_lt_winv W
  obtain ⟨t₂, m2, h2, -, e2⟩ := onto_lap i 0 le_rfl
  obtain ⟨t₁, m1, h1, -, e1⟩ := onto_lap i 1 le_rfl
  have a2 : 1 / w ≤ t₂ := by
    have := EReal.coe_le_coe_iff.mp (show ((-t₂ : ℝ) : EReal) ≤ _ from m2.2); linarith
  have a1 : t₁ ≤ 1 / w := by
    have := EReal.coe_le_coe_iff.mp (show _ ≤ ((-t₁ : ℝ) : EReal) from m1.1); linarith
  have a1' : 1 < t₁ := by
    have := EReal.coe_le_coe_iff.mp (show ((-t₁ : ℝ) : EReal) ≤ _ from m1.2)
    exact lt_of_le_of_ne (by linarith) (Ne.symm h1)
  rw [T_neg_gt i a1'] at e1
  rw [T_neg_gt i (h0.trans_le a2)] at e2
  have e1' : tau w i.c t₁ = i.b := by linarith
  have e2' : tau w i.c t₂ = i.b := by linarith
  refine ⟨t₁, t₂, a1', a1, a2, e1', e2', ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨g1, g2, g3⟩
      refine ⟨g1, ?_⟩
      rw [← e1'] at g3
      exact (tau_strict' i).lt_iff_gt ⟨a1', a1⟩ ⟨g1, g2.le⟩ |>.mp g3
    · rintro ⟨g1, g2⟩
      refine ⟨g1, g2.trans_le a1, ?_⟩
      rw [← e1']
      exact tau_strict' i ⟨g1, g2.le.trans a1⟩ ⟨a1', a1⟩ g2
  · ext s
    constructor
    · rintro ⟨g1, g3⟩
      rw [← e2'] at g3
      exact (tau_strict i).lt_iff_lt a2 g1.le |>.mp g3
    · intro g2
      refine ⟨lt_of_le_of_lt a2 g2, ?_⟩
      rw [← e2']
      exact tau_strict i a2 (a2.trans (le_of_lt g2)) g2

/-- The identity `g · |τ'| · t² η(t) = τ² η(τ)`. -/
lemma gt_mul_right (i : Idx w t₀ cs cm) (h1 : 1 < t) (h2 : t ≠ 1 / w) :
    gR w i.c i.b t * |tau w i.c t * (rr t / t) * (1 / Lam w i.c t - uu i.c t)| *
      (t ^ 2 * eta i.b t) = tau w i.c t ^ 2 * eta i.b (tau w i.c t) := by
  have W := i.sub.W
  have hb0 := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hτ := i.tau_pos h1
  have hq := q_pos i h1
  have ht0 : 0 < t := by linarith
  have hr : rr t ≠ 0 := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (rr_neg W h1 h).ne
    · exact (rr_pos W h).ne'
  have ha := abs_pos.mpr hr
  have e1 : √(tau w i.c t * (tau w i.c t - i.b)) = tau w i.c t * eta i.b (tau w i.c t) := by
    unfold eta
    rw [show tau w i.c t * (tau w i.c t - i.b) = tau w i.c t ^ 2 * (1 - i.b / tau w i.c t) by
      field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hτ.le]
  have e2 : √(t * (t - i.b)) = t * eta i.b t := by
    unfold eta
    rw [show t * (t - i.b) = t ^ 2 * (1 - i.b / t) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq ht0.le]
  have he := (eta_memO hb0 (by linarith : i.b < t)).1.ne'
  unfold gR
  rw [e1, e2, abs_mul, abs_mul, abs_div, abs_of_pos hτ, abs_of_pos ht0, abs_of_pos hq]
  field_simp

lemma gt_mul_left (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) :
    gL i.c i.b t * |phi i.c (phi i.c t) * PP i.c t / t| * (t ^ 2 * eta i.b t) =
      phi i.c (phi i.c t) ^ 2 * eta i.b (phi i.c (phi i.c t)) := by
  have hb0 := i.b_pos
  have ht0 := (i.pt ht).t_pos
  have hP := one_lt_PP' i ht
  have hτ : 0 < phi i.c (phi i.c t) := ht0.trans_le (i.sub.le_phi2 ht.1.le ht.2)
  have e1 : √(phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b)) =
      phi i.c (phi i.c t) * eta i.b (phi i.c (phi i.c t)) := by
    unfold eta
    rw [show phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b) =
      phi i.c (phi i.c t) ^ 2 * (1 - i.b / phi i.c (phi i.c t)) by
        field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hτ.le]
  have e2 : √(t * (t - i.b)) = t * eta i.b t := by
    unfold eta
    rw [show t * (t - i.b) = t ^ 2 * (1 - i.b / t) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq ht0.le]
  have he := (eta_memO hb0 ht.1).1.ne'
  unfold gL
  rw [e1, e2, abs_of_pos (by positivity)]
  field_simp

lemma gR_pos (i : Idx w t₀ cs cm) (h1 : 1 < t) (h2 : t ≠ 1 / w) (hb : i.b < tau w i.c t) :
    0 < gR w i.c i.b t := by
  have W := i.sub.W
  have hb1 := i.sub.H.b_lt_one
  have hτ := i.tau_pos h1
  have hq := q_pos i h1
  have hr : rr t ≠ 0 := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (rr_neg W h1 h).ne
    · exact (rr_pos W h).ne'
  have ha := abs_pos.mpr hr
  have : 0 < √(tau w i.c t * (tau w i.c t - i.b)) := sqrt_pos.mpr (mul_pos hτ (by linarith))
  have : 0 < √(t * (t - i.b)) := sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  unfold gR; positivity

lemma lt_tau_left (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) : i.b < phi i.c (phi i.c t) :=
  ht.1.trans_le (i.sub.le_phi2 ht.1.le ht.2)

lemma gL_pos (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) : 0 < gL i.c i.b t := by
  have hP := one_lt_PP' i ht
  have h0 := (i.pt ht).t_pos
  have h1 := lt_tau_left i ht
  have hb0 := i.b_pos
  have : 0 < √(phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b)) :=
    sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have : 0 < √(t * (t - i.b)) := sqrt_pos.mpr (mul_pos h0 (by linarith [ht.1]))
  unfold gL; positivity

/-! ### The three branches in the coordinate `y` -/

section data
variable (i : Idx w t₀ cs cm)

lemma xi_mem {u v y : ℝ} (hu : i.b ≤ u) (hv : i.b ≤ v) (hy : y ∈ Ioo (eta i.b u) (eta i.b v)) :
    xi i.b y ∈ Ioo u v := by
  have hb := i.b_pos
  have h1 := eta_mem hb hu; have h2 := eta_mem hb hv
  have a1 := xi_lt hb h1.1 hy.1 (hy.2.trans h2.2)
  have a2 := xi_lt hb (h1.1.trans hy.1.le) hy.2 h2.2
  rw [xi_eta hb hu] at a1; rw [xi_eta hb hv] at a2
  exact ⟨a1, a2⟩

lemma xi_mem' {u y : ℝ} (hu : i.b ≤ u) (hy : y ∈ Ioo (eta i.b u) 1) : u < xi i.b y := by
  have hb := i.b_pos
  have h1 := eta_mem hb hu
  have a1 := xi_lt hb h1.1 hy.1 hy.2
  rwa [xi_eta hb hu] at a1

lemma data0 : BrData i.b 0 (eta i.b 1) (Tm i.c) (Tm' w i.c) (gt w i.c i.b) := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have e0 : eta i.b i.b = 0 := by unfold eta; rw [div_self hb.ne', sub_self, sqrt_zero]
  have hm : ∀ y ∈ Ioo 0 (eta i.b 1), xi i.b y ∈ O0 i := fun y hy =>
    xi_mem i le_rfl hb1.le (by rwa [e0])
  refine ⟨le_rfl, (eta_memO hb hb1).1, (eta_mem hb hb1.le).2.le, fun y hy => ?_, fun y hy => ?_,
    fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact hasDerivAt_Tm_lt i (hm y hy).1.le (hm y hy).2
  · rw [Tm_lt]; exact lt_tau_left i (hm y hy)
  · obtain ⟨t, m, h1, h2, e⟩ := onto_lap i 2 hx.le
    have a1 : t ≤ 1 := by
      have := EReal.coe_le_coe_iff.mp (show _ ≤ ((-t : ℝ) : EReal) from m.1); linarith
    have a1' := lt_of_le_of_ne a1 h1
    have e' : Tm i.c t = x := by unfold Tm; linarith
    have h3 : i.b < t := by
      refine lt_of_le_of_ne h2 fun h => ?_
      rw [← h, Tm_lt, i.sub.phi_phi_b] at e'; linarith
    exact ⟨eta i.b t, ⟨(eta_memO hb h3).1, eta_lt hb h2 a1'⟩, by rw [xi_eta hb h2, e']⟩
  · have h := hm y hy
    rw [gt, Tm', ite_eq_left h.2, ite_eq_left h.2, Tm_lt]; exact gt_mul_left i h
  · rw [gt, ite_eq_left (hm y hy).2]; exact gL_le i (hm y hy)
  · rw [gt, ite_eq_left (hm y hy).2]; exact gL_pos i (hm y hy)

lemma data1 {t₁ : ℝ} (h1 : 1 < t₁) (hO : OL i = Ioo 1 t₁) :
    BrData i.b (eta i.b 1) (eta i.b t₁) (Tm i.c) (Tm' w i.c) (gt w i.c i.b) := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hm : ∀ y ∈ Ioo (eta i.b 1) (eta i.b t₁), xi i.b y ∈ OL i := fun y hy => by
    rw [hO]; exact xi_mem i hb1.le (by linarith) hy
  refine ⟨sqrt_nonneg _, eta_lt hb hb1.le h1, (eta_mem hb (by linarith)).2.le, fun y hy => ?_,
    fun y hy => ?_, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact hasDerivAt_Tm_gt i (hm y hy).1
  · rw [Tm_gt i (hm y hy).1]; exact (hm y hy).2.2
  · obtain ⟨t, m, h3, h2, e⟩ := onto_lap i 1 hx.le
    have a1 : t ≤ 1 / w := by
      have := EReal.coe_le_coe_iff.mp (show _ ≤ ((-t : ℝ) : EReal) from m.1); linarith
    have a2 : 1 < t := by
      have := EReal.coe_le_coe_iff.mp (show ((-t : ℝ) : EReal) ≤ _ from m.2)
      exact lt_of_le_of_ne (by linarith) (Ne.symm h3)
    have e' : Tm i.c t = x := by unfold Tm; linarith
    have a3 : t < 1 / w := by
      refine lt_of_le_of_ne a1 fun h => ?_
      rw [Tm_gt i a2, h, tau_crit] at e'
      linarith [i.sub.beta_le]
    have h4 : t ∈ OL i := ⟨a2, a3, by rw [← Tm_gt i a2, e']; exact hx⟩
    rw [hO] at h4
    exact ⟨eta i.b t, ⟨eta_lt hb hb1.le h4.1, eta_lt hb h2 h4.2⟩, by rw [xi_eta hb h2, e']⟩
  · have h := hm y hy
    rw [gt, Tm', ite_eq_right (not_lt.mpr h.1.le), ite_eq_right (not_lt.mpr h.1.le), Tm_gt i h.1]
    exact gt_mul_right i h.1 h.2.1.ne
  · have h := hm y hy
    rw [gt, ite_eq_right (not_lt.mpr h.1.le)]
    exact (gR_le i h.1 h.2.1.ne h.2.2).trans (by norm_num)
  · have h := hm y hy
    rw [gt, ite_eq_right (not_lt.mpr h.1.le)]; exact gR_pos i h.1 h.2.1.ne h.2.2

lemma data2 {t₂ : ℝ} (h2 : 1 / w ≤ t₂) (hO : OR i = Ioi t₂) :
    BrData i.b (eta i.b t₂) 1 (Tm i.c) (Tm' w i.c) (gt w i.c i.b) := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have h0 := one_lt_winv i.sub.W
  have ht₂ : i.b ≤ t₂ := by linarith
  have hm : ∀ y ∈ Ioo (eta i.b t₂) 1, xi i.b y ∈ OR i := fun y hy => by
    rw [hO]; exact xi_mem' i ht₂ hy
  have hm1 : ∀ y ∈ Ioo (eta i.b t₂) 1, 1 < xi i.b y := fun y hy => one_lt_OR i (hm y hy)
  refine ⟨sqrt_nonneg _, (eta_mem hb ht₂).2, le_rfl, fun y hy => ?_,
    fun y hy => ?_, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact hasDerivAt_Tm_gt i (hm1 y hy)
  · rw [Tm_gt i (hm1 y hy)]; exact (hm y hy).2
  · obtain ⟨t, m, h3, h4, e⟩ := onto_lap i 0 hx.le
    have a1 : 1 / w ≤ t := by
      have := EReal.coe_le_coe_iff.mp (show ((-t : ℝ) : EReal) ≤ _ from m.2); linarith
    have a2 := h0.trans_le a1
    have e' : Tm i.c t = x := by unfold Tm; linarith
    have a3 : 1 / w < t := by
      refine lt_of_le_of_ne a1 fun h => ?_
      rw [Tm_gt i a2, ← h, tau_crit] at e'
      linarith [i.sub.beta_le]
    have h5 : t ∈ OR i := ⟨a3, by rw [← Tm_gt i a2, e']; exact hx⟩
    rw [hO] at h5
    exact ⟨eta i.b t, ⟨eta_lt hb ht₂ h5, (eta_mem hb h4).2⟩, by rw [xi_eta hb h4, e']⟩
  · have h := hm y hy; have h1 := hm1 y hy
    rw [gt, Tm', ite_eq_right (not_lt.mpr h1.le), ite_eq_right (not_lt.mpr h1.le), Tm_gt i h1]
    exact gt_mul_right i h1 h.1.ne'
  · have h := hm y hy; have h1 := hm1 y hy
    rw [gt, ite_eq_right (not_lt.mpr h1.le)]
    exact (gR_le i h1 h.1.ne' h.2).trans (by norm_num)
  · have h := hm y hy; have h1 := hm1 y hy
    rw [gt, ite_eq_right (not_lt.mpr h1.le)]; exact gR_pos i h1 h.1.ne' h.2

end data

/-! ### The system -/

lemma measurable_gt (w c b : ℝ) : Measurable (gt w c b) := by
  unfold gt gL gR PP phi r A tau Lam uu rr Dt L
  refine Measurable.ite measurableSet_Iio ?_ ?_ <;> fun_prop

/-- The system of inverse branches belonging to a parameter. -/
structure IsSys (i : Idx w t₀ cs cm) (S : Sys) (t₁ t₂ : ℝ) : Prop where
  h1 : 1 < t₁
  h1' : t₁ ≤ 1 / w
  h2 : 1 / w ≤ t₂
  e1 : tau w i.c t₁ = i.b
  e2 : tau w i.c t₂ = i.b
  o1 : OL i = Ioo 1 t₁
  o2 : OR i = Ioi t₂
  p : S.p = ![0, eta i.b 1, eta i.b t₂]
  q : S.q = ![eta i.b 1, eta i.b t₁, 1]
  g : ∀ k, S.g k = (Ioo (S.p k) (S.q k)).indicator fun y => gt w i.c i.b (xi i.b y)
  inv0 : Inv (fun y => eta i.b (Tm i.c (xi i.b y))) (BrData.s' i.b (Tm i.c) (Tm' w i.c))
    0 (eta i.b 1) 0.917 0 (eta i.b 1) (S.σ 0)
  inv1 : Inv (fun y => eta i.b (Tm i.c (xi i.b y))) (BrData.s' i.b (Tm i.c) (Tm' w i.c))
    (eta i.b 1) (eta i.b t₁) 0.917 (eta i.b t₁) (eta i.b 1) (S.σ 1)
  inv2 : Inv (fun y => eta i.b (Tm i.c (xi i.b y))) (BrData.s' i.b (Tm i.c) (Tm' w i.c))
    (eta i.b t₂) 1 0.917 (eta i.b t₂) 1 (S.σ 2)

theorem exists_isSys (i : Idx w t₀ cs cm) : ∃ S t₁ t₂, IsSys i S t₁ t₂ := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have W := i.sub.W
  have h0 := one_lt_winv W
  obtain ⟨t₁, t₂, h1, h1', h2, e1, e2, o1, o2⟩ := exists_ends i
  obtain ⟨σ₀, s0⟩ := (data0 i).inv_mono hb fun y hy => by
    have h : xi i.b y ∈ O0 i := xi_mem i le_rfl hb1.le (by
      have e0 : eta i.b i.b = 0 := by unfold eta; rw [div_self hb.ne', sub_self, sqrt_zero]
      rwa [e0])
    rw [Tm', ite_eq_left h.2]
    have := lt_tau_left i h; have := one_lt_PP' i h; have := (i.pt h).t_pos
    have : 0 < phi i.c (phi i.c (xi i.b y)) := by linarith
    positivity
  obtain ⟨σ₁, s1⟩ := (data1 i h1 o1).inv_anti hb fun y hy => by
    have h : xi i.b y ∈ OL i := by rw [o1]; exact xi_mem i hb1.le (by linarith) hy
    rw [Tm', ite_eq_right (not_lt.mpr h.1.le)]
    have a1 := i.tau_pos h.1; have a2 := rr_neg W h.1 h.2.1; have a3 := q_pos i h.1
    have a4 : 0 < xi i.b y := by linarith [h.1]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a1.le
      (div_nonpos_of_nonpos_of_nonneg a2.le a4.le)) a3.le
  obtain ⟨σ₂, s2⟩ := (data2 i h2 o2).inv_mono hb fun y hy => by
    have h : xi i.b y ∈ OR i := by rw [o2]; exact xi_mem' i (by linarith) hy
    have h3 := one_lt_OR i h
    rw [Tm', ite_eq_right (not_lt.mpr h3.le)]
    have a1 := i.tau_pos h3; have a2 := rr_pos W h.1; have a3 := q_pos i h3
    have a4 : 0 < xi i.b y := by linarith
    positivity
  exact ⟨⟨![0, eta i.b 1, eta i.b t₂], ![eta i.b 1, eta i.b t₁, 1], ![σ₀, σ₁, σ₂],
    fun k => (Ioo ((![0, eta i.b 1, eta i.b t₂] : Fin 3 → ℝ) k)
      ((![eta i.b 1, eta i.b t₁, 1] : Fin 3 → ℝ) k)).indicator fun y => gt w i.c i.b (xi i.b y)⟩,
    t₁, t₂, h1, h1', h2, e1, e2, o1, o2, rfl, rfl, fun _ => rfl, s0, s1, s2⟩

namespace IsSys

variable {i : Idx w t₀ cs cm} {S : Sys} {t₁ t₂ : ℝ} (R : IsSys i S t₁ t₂)
include R

/-- The data of the `k`-th branch. -/
lemma data (k : Fin 3) : BrData i.b (S.p k) (S.q k) (Tm i.c) (Tm' w i.c) (gt w i.c i.b) := by
  rw [R.p, R.q]
  fin_cases k
  · exact data0 i
  · exact data1 i R.h1 R.o1
  · exact data2 i R.h2 R.o2

lemma inv (k : Fin 3) : ∃ u v, Inv (fun y => eta i.b (Tm i.c (xi i.b y)))
    (BrData.s' i.b (Tm i.c) (Tm' w i.c)) (S.p k) (S.q k) 0.917 u v (S.σ k) := by
  rw [R.p, R.q]
  fin_cases k
  · exact ⟨_, _, R.inv0⟩
  · exact ⟨_, _, R.inv1⟩
  · exact ⟨_, _, R.inv2⟩

lemma g_eq (k : Fin 3) {y : ℝ} (hy : y ∈ Ioo (S.p k) (S.q k)) :
    S.g k y = gt w i.c i.b (xi i.b y) := by rw [R.g k, indicator_of_mem hy]

lemma fine_of {k : Fin 3} {O : Set ℝ} {gg : ℝ → ℝ} {θ ρ : ℝ}
    (hO : ∀ y ∈ Ioo (S.p k) (S.q k), xi i.b y ∈ O)
    (hg : ∀ t ∈ O, gt w i.c i.b t = gg t) (h : FineE (ee i) gg O θ ρ) :
    Fine (S.g k) (Ioo (S.p k) (S.q k)) θ ρ := by
  have hb := i.b_pos
  have hsub := (R.data k).sub
  intro N hN hd
  obtain ⟨G, V, h0, h0', h1, h2, h3⟩ := h (xi i.b '' N) (by
    rintro _ ⟨y, hy, rfl⟩; exact hO y (hN hy)) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    have a1 := hsub (hN hx); have a2 := hsub (hN hy)
    unfold ee
    rw [eta_xi hb ⟨a1.1.le, a1.2⟩, eta_xi hb ⟨a2.1.le, a2.2⟩]; exact hd x hx y hy)
  have hgg : ∀ y ∈ N, S.g k y = gg (xi i.b y) := fun y hy => by
    rw [R.g_eq k (hN hy), hg _ (hO y (hN hy))]
  refine ⟨G, V, h0, h0', fun z hz => by rw [hgg z hz]; exact h1 _ (mem_image_of_mem _ hz), ?_, h3⟩
  obtain ⟨K, k1, k2⟩ := h2.comp (σ := xi i.b) (mapsTo_image _ N) (Or.inl fun x hx y hy hxy => by
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · exact (xi_lt hb (hsub (hN hx)).1.le hxy (hsub (hN hy)).2).le)
  exact ⟨K, fun x hx y hy hxy => by rw [hgg x hx, hgg y hy]; exact k1 x hx y hy hxy, k2⟩

/-- All standing assumptions of the abstract part. -/
theorem good {ρ : ℝ} (hρ : 0 < ρ) (f0 : FineE (ee i) (gL i.c i.b) (O0 i) 0.995 ρ)
    (f1 : FineE (ee i) (gR w i.c i.b) (OL i) 0.995 ρ) (f2 : FineE (ee i) (gR w i.c i.b) (OR i) 0.995 ρ)
    (l0 : ρ / 2 ≤ eta i.b 1) (l1 : ρ / 2 ≤ eta i.b t₁ - eta i.b 1) (l2 : ρ / 2 ≤ 1 - eta i.b t₂) :
    Good S 0.917 0.995 ρ := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have h0 := one_lt_winv i.sub.W
  have hlt := fun k => (R.data k).hpq
  refine
  { p0 := by rw [R.p]; rfl
    q0 := by rw [R.p, R.q]; rfl
    q1 := by
      rw [R.p, R.q]
      change eta i.b t₁ ≤ eta i.b t₂
      rcases (R.h1'.trans R.h2).eq_or_lt with h | h
      · rw [h]
      · exact (eta_lt hb (hb1.trans R.h1).le h).le
    q2 := by rw [R.q]; rfl
    len := ?_
    maps := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.maps
    mapsO := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.mapsO
    surj := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.surj
    mono := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.mono
    contr := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.contr
    fix0 := R.inv0.zero
    top := by rw [R.p]; exact R.inv2.zero
    mσ := fun k => by obtain ⟨u, v, h⟩ := R.inv k; exact h.meas
    mg := fun k => by
      rw [R.g k]; exact ((measurable_gt _ _ _).comp measurable_xi).indicator measurableSet_Ioo
    g0 := fun k x => by
      rw [R.g k]; exact indicator_nonneg (fun y hy => ((R.data k).g3 y hy).le) x
    g1 := fun k x => by
      rw [R.g k]
      exact indicator_apply_le' (fun hx => ((R.data k).g2 x hx).trans (by norm_num))
        fun _ => zero_le_one
    cv := fun k φ _ => by
      obtain ⟨u, v, h⟩ := R.inv k
      refine h.cv (hlt k) ((R.data k).deriv hb) ((R.data k).maps hb) (fun y hy => ?_) φ
      rw [R.g_eq k hy]; exact (R.data k).g_mul hb y hy
    fine := ?_
    r0 := by norm_num
    r1 := by norm_num
    θ0 := by norm_num
    θ1 := by norm_num
    ρ0 := hρ }
  · intro k
    rw [R.p, R.q]
    fin_cases k
    · change ρ / 2 ≤ eta i.b 1 - 0; linarith
    · exact l1
    · exact l2
  · intro k
    fin_cases k
    · refine R.fine_of (O := O0 i) (gg := gL i.c i.b) (fun y hy => ?_) (fun t ht => ?_) f0
      · rw [R.p, R.q] at hy
        have e0 : eta i.b i.b = 0 := by unfold eta; rw [div_self hb.ne', sub_self, sqrt_zero]
        exact xi_mem i le_rfl hb1.le (by rw [e0]; exact hy)
      · rw [gt, ite_eq_left ht.2]
    · refine R.fine_of (O := OL i) (gg := gR w i.c i.b) (fun y hy => ?_) (fun t ht => ?_) f1
      · rw [R.p, R.q] at hy
        rw [R.o1]; exact xi_mem i hb1.le (by linarith [R.h1]) hy
      · rw [gt, ite_eq_right (not_lt.mpr ht.1.le)]
    · refine R.fine_of (O := OR i) (gg := gR w i.c i.b) (fun y hy => ?_) (fun t ht => ?_) f2
      · rw [R.p, R.q] at hy
        rw [R.o2]; exact xi_mem' i (by linarith [R.h2]) hy
      · rw [gt, ite_eq_right (not_lt.mpr (one_lt_OR i ht).le)]

/-- The forward map inverts the branches. -/
lemma fwd (k : Fin 3) : ∀ y ∈ Ioo (0 : ℝ) 1, eta i.b (Tm i.c (xi i.b (S.σ k y))) = y := by
  obtain ⟨u, v, h⟩ := R.inv k; exact h.right

end IsSys

end Crisis
