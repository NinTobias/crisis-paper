module

public import Dynamics.TypicalOrbits
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrability of `ln |f'|` with respect to the invariant measure
-/

@[expose] public section

open Real Set Transfer MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t s q : ℝ}

/-- `|ln|t - p||`; in Lean `log x = log |x|`. -/
def lg (p t : ℝ) : ℝ := |log (t - p)|

lemma lg_nonneg (p t : ℝ) : 0 ≤ lg p t := abs_nonneg _

lemma neg_log_le (p t : ℝ) : -log |t - p| ≤ lg p t := by
  rw [log_abs]; exact neg_le_abs _

/-- `-ln|ln t| ≤ t + |ln|t - 1||`. -/
lemma neg_loglog_le (h0 : 0 < t) (h1 : t ≠ 1) : -log |log t| ≤ t + lg 1 t := by
  have h2 := neg_log_le 1 t
  have h3 : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
  rcases lt_or_gt_of_ne h1 with h | h
  · have h4 : |t - 1| ≤ |log t| := by
      rw [abs_of_neg (by linarith), abs_of_neg (log_neg h0 h)]
      linarith [log_le_sub_one_of_pos h0]
    linarith [log_le_log h3 h4]
  · have h4 : |t - 1| / t ≤ |log t| := by
      rw [abs_of_pos (by linarith), abs_of_pos (log_pos h)]
      have h5 := log_le_sub_one_of_pos (inv_pos.mpr h0)
      rw [log_inv] at h5
      have : (t - 1) / t = 1 - t⁻¹ := by field_simp
      linarith
    have h5 := log_le_log (by positivity) h4
    rw [log_div h3.ne' h0.ne'] at h5
    linarith [log_le_self h0.le]

/-- The bound for one step of `T`. -/
lemma Tm_le (i : Idx w t₀ cs cs) (hc : i.c = cs) (h : i.b < t) (h1 : t ≠ 1) :
    Tm i.c t ≤ 0.5 * t + (0.5 + 0.25 * lg 1 t) := by
  have hb := i.b_pos
  have h0 := hb.trans h
  have hL := (L_cs i.sub.num).2
  rw [← hc] at hL
  have hc0 := i.sub.hc
  have hcs : i.c ≤ 0.2074 := by linarith [i.sub.hle, i.sub.num.hi]
  have h2 := neg_loglog_le h0 h1
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · have Q := i.sub.pt h.le h3
    have e : Tm i.c t = i.c * exp (-phi i.c t) * L (phi i.c t) := by rw [Tm_lt]; unfold phi r; ring
    rw [e, Q.Lam]
    have h4 : L (L t) = -log |log t| := by
      rw [abs_of_neg (log_neg h0 h3)]; rfl
    have h5 : 0 ≤ L i.c + t + L (L t) := by have := Q.LU; rw [Q.Lam] at this; linarith
    have h6 : i.c * exp (-phi i.c t) ≤ 0.25 := by
      have : exp (-phi i.c t) ≤ 1 := exp_le_one_iff.mpr (by linarith [Q.U0])
      calc i.c * exp (-phi i.c t) ≤ 0.2074 * 1 := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ 0.25 * (L i.c + t + L (L t)) := by gcongr
      _ ≤ _ := by linarith
  · rw [Tm_gt i h3]
    unfold tau
    rw [Lam_eq i.sub.W hc0]
    have h4 : Mt t = t + -log |log t| := by
      rw [abs_of_pos (log_pos h3)]; unfold Mt; ring
    have h5 : 0 ≤ L i.c + Mt t := by rw [← Lam_eq i.sub.W hc0]; linarith [i.Lam_ge h3]
    have h6 : i.c * exp (uu i.c t) ≤ 0.25 := by
      have h7 : uu i.c t ≤ 0.03 := by
        rw [uu_eq i.sub.W h3]
        have := i.sub.lam0.2
        have h8 := mul_pos (kap_pos i.sub.W) hc0
        have : kap w * i.c * exp (-Dt w t) ≤ kap w * i.c :=
          mul_le_of_le_one_right h8.le (exp_le_one_iff.mpr (by linarith [Dt_nonneg i.sub.W h3]))
        linarith
      have h8 : exp (uu i.c t) ≤ 1.1 := by
        have h9 := exp_bound_div_one_sub_of_interval (i.uu_pos h3).le (by linarith)
        refine h9.trans ?_
        rw [div_le_iff₀ (by linarith)]; linarith
      calc i.c * exp (uu i.c t) ≤ 0.2074 * 1.1 := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ 0.25 * (L i.c + Mt t) := by gcongr
      _ ≤ _ := by linarith

/-- Logarithmic singularities in the coordinate `y`. -/
lemma lg_xi_le (i : Idx w t₀ cs cs) {p y : ℝ} (hp : i.b < p) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hne : y ≠ eta i.b p) : lg p (xi i.b y) ≤
      xi i.b y + (p + |log (i.b * eta i.b p)|) + |log (y - eta i.b p)| := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hp0 := hb.trans hp
  have hx := lt_xi hb hy
  have m := eta_memO hb hp
  set z := eta i.b p with hz
  have e : p = xi i.b z := (xi_eta hb hp.le).symm
  have d1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have d2 : 0 < 1 - z ^ 2 := by nlinarith [m.1, m.2]
  have h1 : i.b * z * |y - z| ≤ |xi i.b y - p| := by
    rw [e]; unfold xi
    have : i.b / (1 - y ^ 2) - i.b / (1 - z ^ 2) =
        i.b * (y + z) / ((1 - y ^ 2) * (1 - z ^ 2)) * (y - z) := by field_simp; ring
    have hyz : 0 < y + z := add_pos hy.1 m.1
    have hA : 0 < i.b * (y + z) / ((1 - y ^ 2) * (1 - z ^ 2)) := by positivity
    rw [this, abs_mul (i.b * (y + z) / ((1 - y ^ 2) * (1 - z ^ 2))), abs_of_pos hA]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    have h2 : (1 - y ^ 2) * (1 - z ^ 2) ≤ 1 := by
      refine (mul_le_of_le_one_left d2.le ?_).trans ?_ <;> nlinarith
    have h3 : 0 < i.b * z := mul_pos hb m.1
    calc i.b * z * ((1 - y ^ 2) * (1 - z ^ 2)) ≤ i.b * z * 1 := by gcongr
      _ ≤ i.b * (y + z) := by nlinarith [mul_pos hb hy.1]
  have h2 : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h3 : 0 < i.b * z := mul_pos hb m.1
  have h4 := log_le_log (by positivity) h1
  rw [log_mul h3.ne' h2.ne', log_abs (y - z)] at h4
  rw [log_abs] at h4
  have h5 : log (xi i.b y - p) ≤ xi i.b y + p := by
    rw [← log_abs]
    refine (log_le_self (abs_nonneg _)).trans ?_
    rw [abs_le]; constructor <;> linarith
  unfold lg
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (log (i.b * z)), neg_abs_le (log (y - z))]
  · linarith [abs_nonneg (log (i.b * z)), abs_nonneg (log (y - z))]

namespace AtCrisis

variable {i : Idx w t₀ cs cs} {S : Sys} {h : ℝ → ℝ} (A : AtCrisis i S h)
include A

lemma m0_le : ∃ M : ℝ, m0 h ≤ ENNReal.ofReal M • volume.restrict (Ioo (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := A.hN.2
  refine ⟨M, ?_⟩
  unfold m0
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun y =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y)))

lemma int_log (z : ℝ) : Integrable (fun y => |log (y - z)|) (m0 h) := by
  obtain ⟨M, hM⟩ := A.m0_le
  refine Integrable.mono_measure ?_ hM
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have h1 : IntervalIntegrable (fun y => log (y - z)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0 - z) (b := 1 - z)).comp_sub_right z
    simpa using this
  exact (h1.1.mono_set Ioo_subset_Ioc_self).abs

omit A in
lemma ae_ne (z : ℝ) : ∀ᵐ y ∂(m0 h), y ≠ z :=
  m0_ac.ae_le (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.ae_le
    (show ∀ᵐ y : ℝ, y ≠ z by rw [ae_iff]; simp))

omit A in
lemma ae_mem : ∀ᵐ y ∂(m0 h), y ∈ Ioo (0 : ℝ) 1 := m0_ac.ae_le (ae_restrict_mem measurableSet_Ioo)

lemma inv_int {ψ : ℝ → ℝ} (hψ : Nice ψ) : ∫ y, ψ (Fm i y) ∂(m0 h) = ∫ y, ψ y ∂(m0 h) := by
  conv_rhs => rw [← A.m0_inv]
  rw [integral_map (measurable_Fm i).aemeasurable hψ.1.aestronglyMeasurable]

/-- **Drift**: `|x|` is integrable. -/
lemma int_xi : Integrable (fun y => xi i.b y) (m0 h) := by
  have := A.m0_prob
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  -- the logarithmic term, bounded by an integrable function of `y`
  set z := eta i.b 1 with hz
  have m := eta_memO hb hb1
  set C := |log (i.b * z)| with hC
  set Q : ℝ → ℝ := fun y => 0.5 + 0.25 * ((1 + C) + |log (y - z)|) with hQ
  have hQi : Integrable Q (m0 h) :=
    (integrable_const _).add (((integrable_const _).add (A.int_log z)).const_mul _)
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => by rw [hQ]; positivity
  obtain ⟨t₁, t₂, R⟩ := A.R
  have hstep : ∀ᵐ y ∂(m0 h), y ∈ Ioo (0 : ℝ) 1 ∧ xi i.b (Fm i y) ≤ 0.75 * xi i.b y + Q y := by
    filter_upwards [ae_mem, ae_ne z, m0_ac.ae_le A.ae_dom] with y hy hyz hyd
    refine ⟨hy, ?_⟩
    have h1 := (R.F_mem hyd).2
    rw [f2_xi] at h1
    have h2 : xi i.b y ≠ 1 := fun e => hyz (by
      rw [hz, ← e, eta_xi hb ⟨hy.1.le, hy.2⟩])
    have h3 := Tm_le i A.hc (lt_xi hb hy) h2
    have h4 := lg_xi_le i hb1 hy hyz
    have : xi i.b (Fm i y) = Tm i.c (xi i.b y) := by linarith
    rw [this, hQ]; simp only; linarith
  have hxim : Measurable (xi i.b) := measurable_xi
  -- the truncated estimate
  have key : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal ((xi i.b ⁻¹' Iic (n : ℝ)).indicator (xi i.b) y) ∂(m0 h) ≤
      ENNReal.ofReal (4 * ∫ y, Q y ∂(m0 h)) := by
    intro n
    set ψ : ℝ → ℝ := fun y => max 0 (min (xi i.b y) n) with hψ
    have hψn : Nice ψ := by
      refine ⟨measurable_const.max (hxim.min measurable_const), n, fun y => ?_⟩
      rw [hψ, abs_of_nonneg (le_max_left _ _)]
      exact max_le (Nat.cast_nonneg n) (min_le_right _ _)
    have hψi : Integrable ψ (m0 h) := by
      obtain ⟨M, hM⟩ := hψn.2
      exact (integrable_const M).mono' hψn.1.aestronglyMeasurable (Eventually.of_forall hM)
    have hψF : Integrable (fun y => ψ (Fm i y)) (m0 h) := by
      obtain ⟨M, hM⟩ := hψn.2
      exact (integrable_const M).mono' (hψn.1.comp (measurable_Fm i)).aestronglyMeasurable
        (Eventually.of_forall fun y => hM _)
    set I : ℝ → ℝ := (xi i.b ⁻¹' Iic (n : ℝ)).indicator (xi i.b) with hI
    have hS : MeasurableSet (xi i.b ⁻¹' Iic (n : ℝ)) := hxim measurableSet_Iic
    have hpt : ∀ᵐ y ∂(m0 h), 0 ≤ I y ∧ I y ≤ 4 * (Q y + (ψ y - ψ (Fm i y))) := by
      filter_upwards [hstep] with y hy
      have h1 := lt_xi hb hy.1
      have h0 : ψ (Fm i y) ≤ n := max_le (Nat.cast_nonneg n) (min_le_right _ _)
      by_cases hn : xi i.b y ≤ n
      · rw [hI, indicator_of_mem (show y ∈ xi i.b ⁻¹' Iic (n : ℝ) from hn)]
        have h2 : ψ y = xi i.b y := by
          rw [hψ]; simp only; rw [min_eq_left hn, max_eq_right (by linarith)]
        have h3 : ψ (Fm i y) ≤ 0.75 * xi i.b y + Q y := by
          refine max_le (by have := hQ0 y; linarith) ((min_le_left _ _).trans hy.2)
        exact ⟨by linarith, by linarith⟩
      · rw [hI, indicator_of_notMem (show y ∉ xi i.b ⁻¹' Iic (n : ℝ) from hn)]
        have h2 : ψ y = n := by
          rw [hψ]; simp only
          rw [min_eq_right (not_le.mp hn).le, max_eq_right (Nat.cast_nonneg n)]
        exact ⟨le_rfl, by linarith [hQ0 y]⟩
    have hIi : Integrable I (m0 h) := by
      refine (integrable_const (n : ℝ)).mono' (hxim.indicator hS).aestronglyMeasurable ?_
      filter_upwards [hpt] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact indicator_apply_le' (fun h => h) fun _ => Nat.cast_nonneg n
    rw [← ofReal_integral_eq_lintegral_ofReal hIi (hpt.mono fun y hy => hy.1)]
    apply ENNReal.ofReal_le_ofReal
    calc ∫ y, I y ∂(m0 h) ≤ ∫ y, 4 * (Q y + (ψ y - ψ (Fm i y))) ∂(m0 h) :=
          integral_mono_ae hIi ((hQi.add (hψi.sub hψF)).const_mul 4) (hpt.mono fun y hy => hy.2)
      _ = 4 * ∫ y, Q y ∂(m0 h) := by
          have e1 : ∫ y, (Q y + (ψ y - ψ (Fm i y))) ∂(m0 h) =
              ∫ y, Q y ∂(m0 h) + (∫ y, ψ y ∂(m0 h) - ∫ y, ψ (Fm i y) ∂(m0 h)) := by
            rw [← integral_sub hψi hψF]; exact integral_add hQi (hψi.sub hψF)
          rw [integral_const_mul, e1, A.inv_int hψn, sub_self, add_zero]
  -- Fatou's lemma
  have hfin : ∫⁻ y, ENNReal.ofReal (xi i.b y) ∂(m0 h) ≤ ENNReal.ofReal (4 * ∫ y, Q y ∂(m0 h)) := by
    have hlim : ∀ y, liminf (fun n : ℕ =>
        ENNReal.ofReal ((xi i.b ⁻¹' Iic (n : ℝ)).indicator (xi i.b) y)) atTop =
          ENNReal.ofReal (xi i.b y) := by
      intro y
      refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge (xi i.b y)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_mem]
      exact hN.trans (by exact_mod_cast hn)
    calc _ = ∫⁻ y, liminf (fun n : ℕ =>
          ENNReal.ofReal ((xi i.b ⁻¹' Iic (n : ℝ)).indicator (xi i.b) y)) atTop ∂(m0 h) := by
          simp only [hlim]
      _ ≤ liminf (fun n : ℕ => ∫⁻ y,
          ENNReal.ofReal ((xi i.b ⁻¹' Iic (n : ℝ)).indicator (xi i.b) y) ∂(m0 h)) atTop :=
          lintegral_liminf_le fun n => (hxim.indicator (hxim measurableSet_Iic)).ennreal_ofReal
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall key)
  refine ⟨hxim.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_mem.mono fun y hy => (hb.trans (lt_xi hb hy)).le)]
  exact hfin.trans_lt ENNReal.ofReal_lt_top

end AtCrisis

end Crisis
