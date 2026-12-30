module

public import Dynamics.Drift

/-!
# Theorem 12 (2): the Lyapunov exponent
-/

@[expose] public section

open Real Set Transfer MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t s q : ℝ}

/-- `ln |f'|`. -/
def lf (c x : ℝ) : ℝ := log (deriv (f c) x)

lemma measurable_lf (c : ℝ) : Measurable (lf c) := measurable_log.comp (measurable_deriv _)

lemma lf_eq (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) (h : log |x| + 1 / x ≠ 0) :
    lf c x = log c + x + log |log |x| + 1 / x| := by
  unfold lf
  rw [(hasDerivAt_f_ne c hx).deriv, log_mul (mul_pos hc (exp_pos x)).ne' h,
    log_mul hc.ne' (exp_pos x).ne', log_exp, log_abs (log |x| + 1 / x)]

/-- `ln|f'|` on `(-∞, -b)`. -/
lemma lf_left (i : Idx w t₀ cs cs) (ht : i.b < t) (h1 : t ≠ 1 / w) :
    |lf i.c (-t)| ≤ |log i.c| + 2 * t + 2 + lg (1 / w) t := by
  have W := i.sub.W
  have hb := i.b_pos
  have hb8 := i.sub.b_ge
  have t0 : 0 < t := hb.trans ht
  have hw0 : 0 < 1 / w := one_div_pos.mpr W.pos
  have hw2 := winv_hi W
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = log t - 1 / t := ⟨_, rfl⟩
  have hcrit : log (1 / w) - 1 / (1 / w) = 0 := by rw [log_winv W, one_div_one_div]; ring
  have hne : 0 < |t - 1 / w| := abs_pos.mpr (sub_ne_zero.mpr h1)
  -- lower bound for `|κ|`
  have low : |t - 1 / w| / (t + 2) ≤ |κ| := by
    rw [div_le_iff₀ (by linarith)]
    rcases lt_or_gt_of_ne h1 with h | h
    · have h2 := log_le_sub_one_of_pos (div_pos t0 hw0)
      rw [log_div t0.ne' hw0.ne'] at h2
      have h3 : 1 / (1 / w) ≤ 1 / t := one_div_le_one_div_of_le t0 h.le
      have h4 : κ ≤ t / (1 / w) - 1 := by linarith
      have h5 : t / (1 / w) - 1 < 0 := by rw [sub_neg, div_lt_one hw0]; exact h
      rw [abs_of_neg (by linarith : t - 1 / w < 0), abs_of_neg (by linarith : κ < 0)]
      have h6 : t / (1 / w) - 1 = (t - 1 / w) / (1 / w) := by rw [sub_div, div_self hw0.ne']
      have h7 : (1 / w - t) ≤ (-(t / (1 / w) - 1)) * (t + 2) := by
        rw [h6, ← neg_div, div_mul_eq_mul_div, le_div_iff₀ hw0]
        have : 0 ≤ 1 / w - t := by linarith
        nlinarith
      have : (-(t / (1 / w) - 1)) * (t + 2) ≤ -κ * (t + 2) := by gcongr
      linarith
    · have h2 := log_le_sub_one_of_pos (div_pos hw0 t0)
      rw [log_div hw0.ne' t0.ne'] at h2
      have h3 : 1 / t ≤ 1 / (1 / w) := one_div_le_one_div_of_le hw0 h.le
      have h4 : 1 - 1 / w / t ≤ κ := by linarith
      have h5 : 0 < 1 - 1 / w / t := by rw [sub_pos, div_lt_one t0]; exact h
      rw [abs_of_pos (by linarith : 0 < t - 1 / w), abs_of_pos (by linarith : 0 < κ)]
      have h6 : t - 1 / w = (1 - 1 / w / t) * t := by field_simp
      calc t - 1 / w = (1 - 1 / w / t) * t := h6
        _ ≤ κ * (t + 2) := mul_le_mul h4 (by linarith) t0.le (by linarith)
  have hκ0 : κ ≠ 0 := fun h => by
    rw [h, abs_zero] at low
    have : 0 < |t - 1 / w| / (t + 2) := by positivity
    linarith
  have up : |κ| ≤ t + 2 := by
    have h2 := log_le_self t0.le
    have h3 : 1 / t ≤ 1.25 := by rw [div_le_iff₀ t0]; linarith
    have h4 := log_le_sub_one_of_pos (inv_pos.mpr t0)
    rw [log_inv, ← one_div] at h4
    have h5 : 0 < 1 / t := by positivity
    rw [hκ, abs_le]; constructor <;> linarith
  have e : lf i.c (-t) = log i.c + -t + log |κ| := by
    have h2 : log |(-t)| + 1 / (-t) = κ := by
      rw [abs_neg, abs_of_pos t0, hκ, one_div_neg_eq_neg_one_div]; ring
    rw [lf_eq i.sub.hc (by linarith) (by rw [h2]; exact hκ0), h2]
  have h2 := log_le_log (by positivity) low
  rw [log_div hne.ne' (by linarith)] at h2
  have h3 := log_le_self (by linarith : 0 ≤ t + 2)
  have h4 := neg_log_le (1 / w) t
  have h5 := (log_le_self (abs_nonneg κ)).trans up
  have h6 := lg_nonneg (1 / w) t
  rw [e, abs_le]
  constructor
  · linarith [neg_abs_le (log i.c)]
  · linarith [le_abs_self (log i.c)]

/-- `ln|f'|` on `K ∩ (-a, v]`. -/
lemma lf_right (i : Idx w t₀ cs cs) {z : ℝ} (hz : z ∈ Ico (-i.a) 0 ∪ Ioc 0 (kap w * i.c)) :
    |lf i.c z| ≤ |log i.c| + 2 + -log |z| := by
  have ha1 : i.a ≤ 0.022 := i.sub.a_lt
  have hv := i.sub.lam0.2
  have hz0 : z ≠ 0 := by
    rcases hz with h | h
    · exact h.2.ne
    · exact h.1.ne'
  have hs : |z| ≤ 0.022 := by
    rcases hz with h | h
    · rw [abs_of_neg h.2]; linarith [h.1]
    · rw [abs_of_pos h.1]; linarith [h.2]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = |z| := ⟨_, rfl⟩
  have hs0 : 0 < σ := by rw [hσ]; exact abs_pos.mpr hz0
  rw [← hσ] at hs
  -- `-ln σ ≤ 1/(2σ)`
  have hL0 : 0 < -log σ := neg_pos.mpr (log_neg hs0 (by linarith))
  have hL : -log σ ≤ 1 / σ / 2 := by
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos.mpr hs0))
    rw [log_inv, log_sqrt hs0.le] at h1
    have h2 : √σ ≤ 0.25 := by rw [sqrt_le_left (by norm_num)]; linarith
    have h3 : 0 < √σ := sqrt_pos.mpr hs0
    have h4 : 2 * (√σ)⁻¹ ≤ 1 / σ / 2 := by
      have h5 := sq_sqrt hs0.le
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ h3 (by positivity)]
      nlinarith
    linarith
  have hb : 1 / σ / 2 ≤ |log |z| + 1 / z| ∧ |log |z| + 1 / z| ≤ 2 / σ := by
    rw [← hσ]
    have hp : 0 < 1 / σ := by positivity
    have e2 : 2 / σ = 1 / σ + 1 / σ := by ring
    rcases hz with h | h
    · have e : 1 / z = -(1 / σ) := by rw [hσ, abs_of_neg h.2, one_div_neg_eq_neg_one_div, neg_neg]
      rw [e, abs_of_neg (by linarith)]
      constructor <;> linarith
    · have e : 1 / z = 1 / σ := by rw [hσ, abs_of_pos h.1]
      rw [e, abs_of_pos (by linarith)]
      constructor <;> linarith
  have hp : 0 < 1 / σ / 2 := by positivity
  have hne : log |z| + 1 / z ≠ 0 := abs_pos.mp (hp.trans_le hb.1)
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l2' := log_two_lt_d9
  have h1 := log_le_log hp hb.1
  have h2 := log_le_log (hp.trans_le hb.1) hb.2
  rw [log_div (by positivity) (by norm_num), one_div, log_inv] at h1
  rw [log_div (by norm_num) hs0.ne'] at h2
  have hz1 := abs_le.mp (hσ ▸ hs : |z| ≤ 0.022)
  rw [lf_eq i.sub.hc hz0 hne, ← hσ, abs_le]
  rw [← hσ] at h1 h2
  constructor
  · linarith [neg_abs_le (log i.c), hz1.1]
  · linarith [le_abs_self (log i.c), hz1.2]

namespace AtCrisis

variable {i : Idx w t₀ cs cs} {S : Sys} {h : ℝ → ℝ} (A : AtCrisis i S h)
include A

/-- Integrability of a function that is bounded by `ξ` and logarithms. -/
lemma int_of_bound {ψ : ℝ → ℝ} (hψ : Measurable ψ) {C D p : ℝ} (hp : i.b < p)
    (h1 : ∀ᵐ y ∂(m0 h), |ψ y| ≤ C + D * xi i.b y + lg p (xi i.b y)) :
    Integrable ψ (m0 h) := by
  have := A.m0_prob
  refine Integrable.mono' (g := fun y => (C + (p + |log (i.b * eta i.b p)|)) + (D + 1) * xi i.b y +
    |log (y - eta i.b p)|) (((integrable_const _).add (A.int_xi.const_mul _)).add (A.int_log _))
    hψ.aestronglyMeasurable ?_
  filter_upwards [h1, ae_mem, ae_ne (eta i.b p)] with y hy hm hne
  rw [Real.norm_eq_abs]
  have := lg_xi_le i hp hm hne
  linarith

/-- `ln|f'|` is `ν`-integrable. -/
theorem lf_int : Integrable (lf i.c) (nuF i h) := by
  have W := i.sub.W
  have hw := one_lt_winv W
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have I1 : Integrable (lf i.c) (muT i h) := by
    refine (integrable_map_measure (measurable_lf _).aestronglyMeasurable
      (measurable_mxi _).aemeasurable).mpr ?_
    refine A.int_of_bound ((measurable_lf _).comp (measurable_mxi _)) (C := |log i.c| + 2) (D := 2)
      (p := 1 / w) (by linarith) ?_
    filter_upwards [ae_mem, ae_ne (eta i.b (1 / w))] with y hy hne
    have h2 : xi i.b y ≠ 1 / w := fun e => hne (by rw [← e, eta_xi hb ⟨hy.1.le, hy.2⟩])
    have := lf_left i (lt_xi hb hy) h2
    simp only [Function.comp]; linarith
  have I2 : Integrable (lf i.c) ((muT i h).map (f i.c)) := by
    refine (integrable_map_measure (measurable_lf _).aestronglyMeasurable
      (measurable_f _).aemeasurable).mpr ?_
    refine (integrable_map_measure ((measurable_lf _).comp (measurable_f _)).aestronglyMeasurable
      (measurable_mxi _).aemeasurable).mpr ?_
    refine A.int_of_bound (((measurable_lf _).comp (measurable_f _)).comp (measurable_mxi _))
      (C := 2 * |log i.c| + 2) (D := 2) (p := 1) hb1 ?_
    filter_upwards [ae_mem, ae_ne (eta i.b 1)] with y hy hne
    have ht := lt_xi hb hy
    set t := xi i.b y with htdef
    have t0 : 0 < t := hb.trans ht
    have h1 : t ≠ 1 := fun e => hne (by rw [← e, htdef, eta_xi hb ⟨hy.1.le, hy.2⟩])
    have hK := f_mem_Y (i := i) (x := -t) (by linarith) fun e => h1 (by linarith)
    have hK' : f i.c (-t) ∈ Ico (-i.a) 0 ∪ Ioc 0 (kap w * i.c) := by
      rcases hK with (h2 | h2) | h2
      · have h3 := f_left_ge i (x := -t) (by linarith)
        have : f i.c (-t) ≤ -i.b := h2
        linarith [i.sub.H.a_lt_b]
      · exact Or.inl h2
      · exact Or.inr h2
    have h2 := lf_right i hK'
    have hlog : log t ≠ 0 := log_ne_zero_of_pos_of_ne_one t0 h1
    have h3 : -log |f i.c (-t)| = -log i.c + t + -log |log t| := by
      unfold f
      rw [abs_neg, abs_of_pos t0, log_abs, log_mul (mul_pos i.sub.hc (exp_pos _)).ne' hlog,
        log_mul i.sub.hc.ne' (exp_pos _).ne', log_exp, log_abs]; ring
    have h4 := neg_loglog_le t0 h1
    simp only [Function.comp]
    linarith [neg_abs_le (log i.c)]
  unfold nuF
  exact (I1.add_measure I2).smul_measure (by simp)

/-- One step of `T` in the two coordinates. -/
lemma step_log {y : ℝ} (hy : y ∈ S.dom) : lf i.c (-xi i.b y) + lf i.c (f i.c (-xi i.b y)) ≥
    log (1 / 0.917) + log (2 * Fm i y * xi i.b (Fm i y) ^ 2 / i.b) -
      log (2 * y * xi i.b y ^ 2 / i.b) := by
  obtain ⟨t₁, t₂, R⟩ := A.R
  have hb := i.b_pos
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  have D := R.data k
  have hy01 := D.sub hk
  have hFy := (R.F_mem hy).1
  have hτ := D.lt y hk
  have hlow := D.low hb y hk
  set t := xi i.b y with ht
  have ht0 := hb.trans (lt_xi hb hy01)
  have hxiF : xi i.b (Fm i y) = Tm i.c t := by unfold Fm; rw [xi_eta hb hτ.le]
  -- the derivative of `T`
  have hx0 : -t ≠ 0 := by linarith
  have hfx0 : f i.c (-t) ≠ 0 := by
    intro e
    have : Tm i.c t = 0 := by unfold Tm; rw [e]; unfold f; simp
    linarith
  have d1 := hasDerivAt_f_ne i.c hx0
  have d2 := hasDerivAt_f_ne i.c hfx0
  have d3 : HasDerivAt (Tm i.c) (deriv (f i.c) (f i.c (-t)) * deriv (f i.c) (-t)) t := by
    have h1 := (d1.differentiableAt.hasDerivAt.comp t (hasDerivAt_neg t))
    have h2 := (d2.differentiableAt.hasDerivAt.comp t h1).neg
    refine HasDerivAt.congr_deriv h2 (by ring)
  have e1 : Tm' w i.c t = deriv (f i.c) (f i.c (-t)) * deriv (f i.c) (-t) :=
    (D.d y hk).unique d3
  -- the relation between the derivatives
  have hη : eta i.b t = y := eta_xi hb ⟨hy01.1.le, hy01.2⟩
  have hηF : eta i.b (Tm i.c t) = Fm i y := rfl
  have e2 : |BrData.s' i.b (Tm i.c) (Tm' w i.c) y| * (2 * Fm i y * xi i.b (Fm i y) ^ 2 / i.b) =
      |Tm' w i.c t| * (2 * y * t ^ 2 / i.b) := by
    unfold BrData.s'
    rw [← ht, hη, hηF, hxiF, abs_div, abs_mul, abs_of_pos (by have := hy01.1; positivity : 0 < t ^ 2 * y),
      abs_of_pos (by have := hFy.1; have := hb.trans hτ; positivity : 0 < Tm i.c t ^ 2 * Fm i y)]
    have := hFy.1.ne'; have := (hb.trans hτ).ne'
    field_simp
  have p1 : 0 < 2 * Fm i y * xi i.b (Fm i y) ^ 2 / i.b := by
    rw [hxiF]; have := hFy.1; have := hb.trans hτ; positivity
  have p2 : 0 < 2 * y * t ^ 2 / i.b := by have := hy01.1; positivity
  have p3 : 0 < |BrData.s' i.b (Tm i.c) (Tm' w i.c) y| := by
    by_contra hcon
    have : |BrData.s' i.b (Tm i.c) (Tm' w i.c) y| = 0 := le_antisymm (not_lt.mp hcon) (abs_nonneg _)
    rw [this] at hlow; norm_num at hlow
  have p4 : 0 < |Tm' w i.c t| := by
    by_contra hcon
    have h0 : |Tm' w i.c t| = 0 := le_antisymm (not_lt.mp hcon) (abs_nonneg _)
    rw [h0, zero_mul] at e2
    exact (mul_pos p3 p1).ne' e2
  have hne := abs_pos.mp p4
  rw [e1] at hne
  have e3 : lf i.c (-t) + lf i.c (f i.c (-t)) = log |Tm' w i.c t| := by
    unfold lf
    rw [e1, log_abs, log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), add_comm]
  have e4 := congrArg log e2
  rw [log_mul p3.ne' p1.ne', log_mul p4.ne' p2.ne'] at e4
  have e5 : log (1 / 0.917) ≤ log |BrData.s' i.b (Tm i.c) (Tm' w i.c) y| := by
    refine log_le_log (by norm_num) ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  rw [e3]; linarith

/-- **Theorem 12 (2)**, the exponent is positive. -/
theorem lyap_pos : log (1 / 0.917) / 2 ≤ ∫ x, lf i.c x ∂(nuF i h) := by
  have hPm := A.m0_prob
  have hb := i.b_pos
  have hbx : i.b < 1 := i.sub.H.b_lt_one
  obtain ⟨t₁, t₂, R⟩ := A.R
  have hc := i.sub.hc
  have W := i.sub.W
  -- transfer of almost everywhere statements to the coordinate `y`
  have tr : ∀ p : ℝ → Prop, (∀ᵐ x ∂(nuF i h), p x) → ∀ᵐ y ∂(m0 h), p (-xi i.b y) := by
    intro p hp
    rw [ae_iff, nu_zero] at hp
    exact ae_of_ae_map (measurable_mxi _).aemeasurable (ae_iff.mpr hp.1)
  have hF : MeasurePreserving (Fm i) (m0 h) (m0 h) := ⟨measurable_Fm i, A.m0_inv⟩
  have h1 := tr _ (A.averages A.lf_int)
  have h2 : ∀ᵐ y ∂(m0 h), ∀ n, (Fm i)^[n] y ∈ S.dom :=
    ae_all_iff.mpr fun n => (hF.iterate n).quasiMeasurePreserving.ae (m0_ac.ae_le A.ae_dom)
  -- a set to which almost every orbit returns
  set E := Icc (-xi i.b (3 / 4)) (-xi i.b (1 / 4)) with hE
  have q1 : i.b < xi i.b (1 / 4) := lt_xi hb ⟨by norm_num, by norm_num⟩
  have q2 : xi i.b (1 / 4) < xi i.b (3 / 4) := xi_lt hb (by norm_num) (by norm_num) (by norm_num)
  have hE0 : nuF i h E ≠ 0 := by
    intro h0
    have h3 := A.K_null h0
    have h4 : Ioo (-xi i.b (3 / 4)) (-xi i.b (1 / 4)) ⊆ E ∩ K w i.c i.a i.b := fun x hx =>
      ⟨Ioo_subset_Icc_self hx, Or.inl (Or.inl (mem_Iic.mpr (by linarith [hx.2])))⟩
    have h5 := measure_mono_null h4 h3
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h5; linarith
  have h3 := tr _ (A.visits measurableSet_Icc hE0)
  obtain ⟨y, hy1, hy2, hy3⟩ := (h1.and (h2.and h3)).exists
  set x := -xi i.b y with hx
  -- the orbits agree
  have horb : ∀ n, -xi i.b ((Fm i)^[n] y) = (f i.c)^[2 * n] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', (R.F_mem (hy2 n)).2, ih,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  set G : ℝ → ℝ := fun y => log (2 * y * xi i.b y ^ 2 / i.b) with hG
  have hmem : ∀ n, (Fm i)^[n] y ∈ Ioo (0 : ℝ) 1 := fun n => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hy2 n)
    exact (R.data k).sub hk
  -- the telescoping sum
  have htel : ∀ n : ℕ, n * log (1 / 0.917) + G ((Fm i)^[n] y) - G y ≤
      ∑ k ∈ Finset.range (2 * n), lf i.c ((f i.c)^[k] x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have h4 := A.step_log (hy2 n)
      rw [horb n] at h4
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      push_cast
      simp only [hG] at ih ⊢
      linarith
  -- visits happen at even times
  have hvis : ∃ᶠ n : ℕ in atTop, log (1 / 0.917) / 2 - (|G (1 / 4)| + |G y| + |log (i.b / 2)|) / n ≤
      avg i.c (lf i.c) n x := by
    refine (hy3.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
    obtain ⟨hn, hn0⟩ := hn
    obtain ⟨j, hj⟩ := Nat.even_or_odd' n
    rcases hj with rfl | rfl
    · have hj0 : (0 : ℝ) < j := by
        have : 0 < j := by omega
        exact_mod_cast this
      rw [← horb j] at hn
      have m := hmem j
      have h5 : 1 / 4 ≤ (Fm i)^[j] y := by
        by_contra hcon; push Not at hcon
        have := xi_lt hb m.1.le hcon (by norm_num)
        linarith [hn.2]
      have h6 : log (i.b / 2) ≤ G ((Fm i)^[j] y) := by
        refine log_le_log (by positivity) ?_
        rw [le_div_iff₀ hb]
        have h7 := lt_xi hb m
        calc i.b / 2 * i.b = 2 * (1 / 4) * i.b ^ 2 := by ring
          _ ≤ _ := by gcongr
      have h7 := htel j
      unfold avg
      push_cast
      rw [le_inv_mul_iff₀ (by positivity)]
      have e : 2 * (j : ℝ) * (log (1 / 0.917) / 2 - (|G (1 / 4)| + |G y| + |log (i.b / 2)|) / (2 * j)) =
          j * log (1 / 0.917) - (|G (1 / 4)| + |G y| + |log (i.b / 2)|) := by field_simp
      rw [e]
      linarith [neg_abs_le (log (i.b / 2)), le_abs_self (G y), abs_nonneg (G (1 / 4))]
    · exfalso
      rw [Function.iterate_succ_apply', ← horb j] at hn
      have h5 := f_left_ge i (x := -xi i.b ((Fm i)^[j] y)) (by linarith [lt_xi hb (hmem j)])
      linarith [hn.2, i.sub.H.a_lt_b]
  have hlim : Tendsto (fun n : ℕ => log (1 / 0.917) / 2 -
      (|G (1 / 4)| + |G y| + |log (i.b / 2)|) / n) atTop (𝓝 (log (1 / 0.917) / 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto_of_frequently hlim hy1 hvis

/-- The chain rule along almost every orbit. -/
lemma ae_chain : ∀ᵐ x ∂(nuF i h), ∀ n, log |deriv ((f i.c)^[n]) x| =
    ∑ k ∈ Finset.range n, lf i.c ((f i.c)^[k] x) := by
  have W := i.sub.W
  have h0 : ∀ᵐ x ∂(nuF i h), ∀ n, (f i.c)^[n] x ∉ ({0, -(1 / w)} : Set ℝ) := by
    refine A.nu_ac.ae_le (ae_all_iff.mpr fun n => ?_)
    rw [ae_iff]
    simp only [not_not]
    exact preimage_iterate_null W i.sub.hc ((Set.toFinite _).measure_zero _) n
  filter_upwards [h0] with x hx
  have hx' : ∀ n, (f i.c)^[n] x ≠ 0 ∧ (f i.c)^[n] x ≠ -(1 / w) := fun n =>
    ⟨fun e => hx n (Or.inl e), fun e => hx n (Or.inr e)⟩
  have hd : ∀ n, HasDerivAt ((f i.c)^[n]) (∏ k ∈ Finset.range n, deriv (f i.c) ((f i.c)^[k] x)) x := by
    intro n
    induction n with
    | zero => simpa using hasDerivAt_id x
    | succ n ih =>
      rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
      exact ((hasDerivAt_f_ne i.c (hx' n).1).differentiableAt.hasDerivAt).comp x ih
  intro n
  rw [(hd n).deriv, log_abs, log_prod fun k _ => ?_]
  · rfl
  · exact (crit_iff W i.sub.hc (hx' k).1).not.mpr (hx' k).2

end AtCrisis

/-- Theorem 12 for the system built above. -/
lemma attractor_aux {i : Idx w t₀ cs cs} {S : Sys} {h : ℝ → ℝ} (A : AtCrisis i S h) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (K w i.c i.a i.b)ᶜ = 0 ∧
      Ergodic (f i.c) ν ∧ volume.restrict (K w i.c i.a i.b) ≪ ν ∧
      (∀ m : Measure ℝ, IsProbabilityMeasure m → m ≪ volume → m (K w i.c i.a i.b)ᶜ = 0 →
        MeasurePreserving (f i.c) m m → m = ν) ∧
      (∀ ψ : ℝ → ℝ, Integrable ψ ν → ∀ᵐ x : ℝ, x ∈ K w i.c i.a i.b →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ψ ((f i.c)^[k] x)) atTop
          (𝓝 (∫ x, ψ x ∂ν))) ∧
      (∀ᵐ x : ℝ, x ∈ K w i.c i.a i.b → ∀ U : Set ℝ, IsOpen U → (U ∩ K w i.c i.a i.b).Nonempty →
        ∃ᶠ n in atTop, (f i.c)^[n] x ∈ U) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ᵐ x : ℝ, x ∈ K w i.c i.a i.b →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log |deriv ((f i.c)^[n]) x|) atTop (𝓝 lam) := by
  refine ⟨nuF i h, A.nu_prob, A.nu_ac, A.nu_K, A.nu_erg, ?_, fun m h1 h2 h3 h4 => ?_, fun ψ hψ => ?_,
    A.ae_K A.dense, ∫ x, lf i.c x ∂(nuF i h), ?_, ?_⟩
  · intro E hE
    have hKm : MeasurableSet (K w i.c i.a i.b) :=
      (measurableSet_Iic.union measurableSet_Ico).union measurableSet_Ioc
    rw [Measure.restrict_apply₀' hKm.nullMeasurableSet]; exact A.K_null hE
  · exact A.unique m h2 h3 h4
  · exact A.ae_K (A.averages hψ)
  · refine lt_of_lt_of_le ?_ A.lyap_pos
    have : 0 < log (1 / 0.917) := log_pos (by norm_num)
    linarith
  · refine A.ae_K ?_
    filter_upwards [A.averages A.lf_int, A.ae_chain] with x h1 h2
    refine h1.congr fun n => ?_
    rw [h2 n]; rfl

/-- **Theorem 12.** Let `c = c*`. There is exactly one absolutely continuous `f`-invariant
probability measure `ν` on `K`. It is ergodic, and Lebesgue measure on `K` is absolutely continuous
with respect to `ν`. For almost every `x ∈ K` the time averages of every `ν`-integrable function
converge to its `ν`-integral, the orbit of `x` is dense in `K`, and the Lyapunov exponent exists and
is a positive constant `λ`. -/
theorem attractor (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    (H : IsCycle cs a b) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (K w cs a b)ᶜ = 0 ∧
      Ergodic (f cs) ν ∧ volume.restrict (K w cs a b) ≪ ν ∧
      (∀ m : Measure ℝ, IsProbabilityMeasure m → m ≪ volume → m (K w cs a b)ᶜ = 0 →
        MeasurePreserving (f cs) m m → m = ν) ∧
      (∀ ψ : ℝ → ℝ, Integrable ψ ν → ∀ᵐ x : ℝ, x ∈ K w cs a b →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ψ ((f cs)^[k] x)) atTop
          (𝓝 (∫ x, ψ x ∂ν))) ∧
      (∀ᵐ x : ℝ, x ∈ K w cs a b → ∀ U : Set ℝ, IsOpen U → (U ∩ K w cs a b).Nonempty →
        ∃ᶠ n in atTop, (f cs)^[n] x ∈ U) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ᵐ x : ℝ, x ∈ K w cs a b →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log |deriv ((f cs)^[n]) x|) atTop (𝓝 lam) := by
  obtain ⟨i, S, h, rfl, rfl, A⟩ := exists_atCrisis W T0 hcs C H
  have := attractor_aux A
  rw [A.hc] at this
  exact this

end Crisis
