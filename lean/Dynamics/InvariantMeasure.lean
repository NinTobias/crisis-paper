import Dynamics.Orbits
import Dynamics.Density
import Dynamics.Birkhoff

/-!
# Theorem 12 (1): the invariant measure at the crisis
-/

open Real Set Transfer MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace Crisis

variable {w t₀ cs a b c t s q : ℝ}

/-- Everything that is used about the system at `c = c*`. -/
structure AtCrisis (i : Idx w t₀ cs cs) (S : Sys) (h : ℝ → ℝ) : Prop where
  hc : i.c = cs
  R : ∃ t₁ t₂, IsSys i S t₁ t₂
  hh : S.q 1 = S.p 2
  hN : Nice h
  h0 : ∀ x, 0 ≤ h x
  hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < h x
  hm : mass h = 1
  inv : ∀ ψ, Nice ψ → mass (fun x => ψ (Fm i x) * h x) = mass fun x => ψ x * h x
  erg : ∀ E : Set ℝ, MeasurableSet E →
      (∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), (Fm i x ∈ E ↔ x ∈ E)) →
      volume (E ∩ Ioo 0 1) = 0 ∨ volume (Eᶜ ∩ Ioo 0 1) = 0

theorem exists_atCrisis (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀))
    (C : IsCrisis w cs) (H : IsCycle cs a b) :
    ∃ (i : Idx w t₀ cs cs) (S : Sys) (h : ℝ → ℝ), i.a = a ∧ i.b = b ∧ AtCrisis i S h := by
  let i : Idx w t₀ cs cs := ⟨cs, a, b, ⟨W, T0, hcs, C, hcs.1, le_rfl, H⟩, le_rfl⟩
  obtain ⟨ρ, η, hρ, hη, huni⟩ := uniform (w := w) W T0 hcs ⟨hcs.1, le_rfl⟩
  obtain ⟨S, t₁, t₂, R⟩ := exists_isSys i
  obtain ⟨G, hP⟩ := huni i S t₁ t₂ R
  have h0 := one_lt_winv W
  have hβ : tau w i.c (1 / w) = i.b := by rw [tau_crit]; exact C.cycle_eq W T0 hcs.1 H
  have e1 : t₁ = 1 / w := (tau_strict' i).injOn ⟨R.h1, R.h1'⟩ (right_mem_Ioc.mpr h0) (R.e1.trans hβ.symm)
  have e2 : t₂ = 1 / w := (tau_strict i).injOn R.h2 (mem_Ici.mpr le_rfl) (R.e2.trans hβ.symm)
  have hh : S.q 1 = S.p 2 := by
    rw [R.p, R.q]; change eta b t₁ = eta b t₂; rw [e1, e2]
  obtain ⟨h, n1, n2, n3, n4, n5⟩ := G.exists_density hη hP hh
  obtain ⟨m1, m2⟩ := G.invariant hh n1 n5 (measurable_Fm i) fun k y hy => R.fwd k y hy
  exact ⟨i, S, h, rfl, rfl, ⟨rfl, ⟨t₁, t₂, R⟩, hh, n1, n2, n3, n4, m1, m2⟩⟩

/-- The invariant measure in the coordinate `y`. -/
def m0 (h : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun y => ENNReal.ofReal (h y)

/-- The measure `μ` on `(-∞, -b)`, invariant under `T`. -/
def muT (i : Idx w t₀ cs cs) (h : ℝ → ℝ) : Measure ℝ := (m0 h).map fun y => -xi i.b y

/-- The invariant measure of `f`. -/
def nuF (i : Idx w t₀ cs cs) (h : ℝ → ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (muT i h + (muT i h).map (f i.c))

lemma measurable_mxi (b : ℝ) : Measurable fun y => -xi b y := measurable_xi.neg

namespace AtCrisis

variable {i : Idx w t₀ cs cs} {S : Sys} {h : ℝ → ℝ} (A : AtCrisis i S h)
include A

lemma m0_apply {E : Set ℝ} (hE : MeasurableSet E) :
    m0 h E = ENNReal.ofReal (mass fun x => E.indicator (fun _ => 1) x * h x) := by
  unfold m0
  rw [withDensity_apply _ hE, Measure.restrict_restrict hE, mass,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have e : (fun x => E.indicator (fun _ => (1 : ℝ)) x * h x) = E.indicator h := by
    funext x; by_cases hx : x ∈ E
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [e, integral_indicator hE, Measure.restrict_restrict hE]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall A.h0)).symm
  have : IntegrableOn h (Ioc 0 1) := (A.hN.ii 0 1).1
  exact this.mono_set (inter_subset_right.trans Ioo_subset_Ioc_self)

lemma m0_prob : IsProbabilityMeasure (m0 h) := ⟨by
  rw [A.m0_apply MeasurableSet.univ]
  simp only [indicator_univ, one_mul]
  rw [show mass (fun x => h x) = 1 from A.hm, ENNReal.ofReal_one]⟩

omit A in
lemma m0_ac : m0 h ≪ volume.restrict (Ioo (0 : ℝ) 1) := withDensity_absolutelyContinuous _ _

lemma null_of_m0 {E : Set ℝ} (hE : m0 h E = 0) : volume (E ∩ Ioo 0 1) = 0 := by
  have h1 : volume.restrict (Ioo (0 : ℝ) 1) ≪ m0 h := by
    refine withDensity_absolutelyContinuous' A.hN.1.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ENNReal.ofReal_pos.mpr (A.hpos x hx)).ne'
  have := h1 hE
  rwa [Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at this

/-- Almost every point lies in the domain of the three branches. -/
lemma ae_dom : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), y ∈ S.dom := by
  obtain ⟨t₁, t₂, R⟩ := A.R
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null (t := {S.q 0, S.q 1}) (fun y hy => ?_) ((Set.toFinite _).measure_zero _)
  simp only [mem_ofPred_eq, Classical.not_imp] at hy
  obtain ⟨hy, hd⟩ := hy
  by_contra hcon
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcon
  refine hd (mem_iUnion.mpr ?_)
  have p0 : S.p 0 = 0 := by rw [R.p]; rfl
  have q0 : S.q 0 = S.p 1 := by rw [R.p, R.q]; rfl
  have q2 : S.q 2 = 1 := by rw [R.q]; rfl
  rcases lt_or_gt_of_ne hcon.1 with h1 | h1
  · exact ⟨0, by rw [p0]; exact hy.1, h1⟩
  rcases lt_or_gt_of_ne hcon.2 with h2 | h2
  · exact ⟨1, by rw [← q0]; exact h1, h2⟩
  · exact ⟨2, by rw [← A.hh]; exact h2, by rw [q2]; exact hy.2⟩

lemma ae_conj : ∀ᵐ y ∂(m0 h), -xi i.b (Fm i y) = f i.c (f i.c (-xi i.b y)) := by
  obtain ⟨t₁, t₂, R⟩ := A.R
  exact m0_ac.ae_le (A.ae_dom.mono fun y hy => (R.F_mem hy).2)

lemma m0_inv : (m0 h).map (Fm i) = m0 h := by
  ext E hE
  rw [Measure.map_apply (measurable_Fm i) hE, A.m0_apply hE, A.m0_apply (measurable_Fm i hE)]
  congr 1
  exact A.inv _ ((Nice.const 1).indicator hE)

lemma mu_prob : IsProbabilityMeasure (muT i h) :=
  have := A.m0_prob
  Measure.isProbabilityMeasure_map (measurable_mxi _).aemeasurable

omit A in
lemma mu_apply {E : Set ℝ} (hE : MeasurableSet E) : muT i h E = m0 h ((fun y => -xi i.b y) ⁻¹' E) :=
  Measure.map_apply (measurable_mxi _) hE

/-- `μ` is invariant under `T = f ∘ f`. -/
lemma mu_inv : ((muT i h).map (f i.c)).map (f i.c) = muT i h := by
  rw [Measure.map_map (measurable_f _) (measurable_f _)]
  unfold muT
  rw [Measure.map_map ((measurable_f _).comp (measurable_f _)) (measurable_mxi _)]
  calc _ = (m0 h).map ((fun y => -xi i.b y) ∘ Fm i) :=
        Measure.map_congr (A.ae_conj.mono fun y hy => hy.symm)
    _ = _ := by rw [← Measure.map_map (measurable_mxi _) (measurable_Fm i), A.m0_inv]

lemma nu_prob : IsProbabilityMeasure (nuF i h) := by
  have := A.mu_prob
  have : IsProbabilityMeasure ((muT i h).map (f i.c)) :=
    Measure.isProbabilityMeasure_map (measurable_f _).aemeasurable
  refine ⟨?_⟩
  unfold nuF
  rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma nu_inv : MeasurePreserving (f i.c) (nuF i h) (nuF i h) := by
  refine ⟨measurable_f _, ?_⟩
  unfold nuF
  rw [Measure.map_smul, Measure.map_add _ _ (measurable_f _), A.mu_inv, add_comm]

omit A in
lemma nu_zero {E : Set ℝ} : nuF i h E = 0 ↔ muT i h E = 0 ∧ (muT i h).map (f i.c) E = 0 := by
  unfold nuF
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero]
  simp

/-- `μ` lives on `(-∞, -b)`. -/
lemma mu_ae : ∀ᵐ x ∂(muT i h), x < -i.b := by
  unfold muT
  rw [ae_map_iff (measurable_mxi _).aemeasurable measurableSet_Iio]
  refine m0_ac.ae_le ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
  linarith [lt_xi i.b_pos hy]

lemma mu_ac : muT i h ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [mu_apply hN]
  refine m0_ac ?_
  rw [Measure.restrict_apply (measurable_mxi _ hN)]
  have hb := i.b_pos
  refine measure_mono_null (t := (fun x => eta i.b (-x)) '' (N ∩ Iio (-i.b))) (fun y hy => ?_) ?_
  · have h1 := lt_xi hb hy.2
    exact ⟨-xi i.b y, ⟨hy.1, by change -xi i.b y < -i.b; linarith⟩, by
      simp only [neg_neg]; exact eta_xi hb ⟨hy.2.1.le, hy.2.2⟩⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x hx => ?_)
      (measure_mono_null inter_subset_left hN0)
    have h1 : i.b < -x := by have : x < -i.b := hx.2; linarith
    exact ((hasDerivAt_eta hb h1).comp x (hasDerivAt_neg x)).differentiableAt.differentiableWithinAt

lemma map_ac : (muT i h).map (f i.c) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply (measurable_f _) hN]
  exact A.mu_ac (preimage_null i.sub.W i.sub.hc hN0)

/-- `ν` is absolutely continuous. -/
lemma nu_ac : nuF i h ≪ volume := fun _ hN => nu_zero.mpr ⟨A.mu_ac hN, A.map_ac hN⟩

lemma null_left {E : Set ℝ} (hE : MeasurableSet E) (h0 : muT i h E = 0) :
    volume (E ∩ Iio (-i.b)) = 0 := by
  have hb := i.b_pos
  rw [mu_apply hE] at h0
  refine measure_mono_null (fun x hx => ?_) (null_xi i (A.null_of_m0 h0) inter_subset_right)
  have h1 : i.b < -x := by have : x < -i.b := hx.2; linarith
  have e : -xi i.b (eta i.b (-x)) = x := by rw [xi_eta hb h1.le, neg_neg]
  exact ⟨eta i.b (-x), ⟨by change -xi i.b (eta i.b (-x)) ∈ E; rw [e]; exact hx.1, eta_memO hb h1⟩, e⟩

omit A in
/-- `f` maps `(-∞, -b)` onto the inner part of the rest of `K`. -/
lemma onto_Y {x : ℝ} (hx : x ∈ Ioo (-i.a) 0 ∪ Ioo 0 (kap w * i.c)) : ∃ z < -i.b, f i.c z = x := by
  have W := i.sub.W
  have h0 := one_lt_winv W
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hcont : ∀ u v : ℝ, v < 0 → ContinuousOn (f i.c) (Icc u v) := fun u v hv z hz =>
    (hasDerivAt_f_ne i.c (by linarith [hz.2] : z ≠ 0)).continuousAt.continuousWithinAt
  have f1 : f i.c (-1) = 0 := by unfold f; simp
  rcases hx with hx | hx
  · obtain ⟨z, hz, e⟩ := intermediate_value_Icc' (by linarith : (-1 : ℝ) ≤ -i.b)
      (hcont _ _ (by linarith)) (by rw [f1, i.sub.H.map_b]; exact ⟨hx.1.le, hx.2.le⟩)
    refine ⟨z, lt_of_le_of_ne hz.2 fun h => ?_, e⟩
    rw [h, i.sub.H.map_b] at e; linarith [hx.1]
  · obtain ⟨z, hz, e⟩ := intermediate_value_Icc' (by linarith : -(1 / w) ≤ (-1 : ℝ))
      (hcont _ _ (by norm_num)) (by rw [f1, f_crit W]; exact ⟨hx.1.le, hx.2.le⟩)
    exact ⟨z, by linarith [hz.2], e⟩

/-- Lebesgue measure on `K` is absolutely continuous with respect to `ν`. -/
lemma K_null {E : Set ℝ} (hE : nuF i h E = 0) : volume (E ∩ K w i.c i.a i.b) = 0 := by
  obtain ⟨E', hEE, hE', h0⟩ := exists_measurable_superset_of_null hE
  obtain ⟨h1, h2⟩ := nu_zero.mp h0
  rw [Measure.map_apply (measurable_f _) hE'] at h2
  have n1 := A.null_left hE' h1
  have n2 := A.null_left (measurable_f _ hE') h2
  have hb := i.b_pos
  have n3 : volume (f i.c '' (f i.c ⁻¹' E' ∩ Iio (-i.b))) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x hx => ?_) n2
    have : x < -i.b := hx.2
    exact (hasDerivAt_f_ne i.c (by linarith : x ≠ 0)).differentiableAt.differentiableWithinAt
  refine measure_mono_null (t := (E' ∩ Iio (-i.b)) ∪ (f i.c '' (f i.c ⁻¹' E' ∩ Iio (-i.b))) ∪
    {-i.b, -i.a, kap w * i.c}) (fun x hx => ?_) (measure_union_null (measure_union_null n1 n3)
      ((Set.toFinite _).measure_zero _))
  obtain ⟨hxE, hxK⟩ := hx
  have key : x ∈ Ioo (-i.a) 0 ∪ Ioo 0 (kap w * i.c) →
      x ∈ f i.c '' (f i.c ⁻¹' E' ∩ Iio (-i.b)) := fun h => by
    obtain ⟨z, hz, e⟩ := onto_Y h
    exact ⟨z, ⟨by rw [mem_preimage, e]; exact hEE hxE, hz⟩, e⟩
  rcases hxK with (hx | hx) | hx
  · rcases (mem_Iic.mp hx).eq_or_lt with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl ⟨hEE hxE, h⟩)
  · rcases hx.1.eq_or_lt with h | h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inl (Or.inr (key (Or.inl ⟨h, hx.2⟩)))
  · rcases hx.2.eq_or_lt with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (Or.inr (key (Or.inr ⟨hx.1, h⟩)))

/-- `ν`-almost every statement holds for Lebesgue-almost every point of `K`. -/
lemma ae_K {p : ℝ → Prop} (hp : ∀ᵐ x ∂(nuF i h), p x) : ∀ᵐ x : ℝ, x ∈ K w i.c i.a i.b → p x := by
  rw [ae_iff] at hp ⊢
  refine measure_mono_null (fun x hx => ?_) (A.K_null hp)
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  exact ⟨hx.2, hx.1⟩

omit A in
lemma f_mem_Y {x : ℝ} (hx : x < -i.b) (h1 : x ≠ -1) : f i.c x ∈ K w i.c i.a i.b := by
  have W := i.sub.W
  have hb := i.b_pos
  have hc := i.sub.hc
  rcases lt_or_gt_of_ne h1 with h | h
  · refine Or.inr ⟨?_, ?_⟩
    · unfold f
      have : 0 < log |x| := log_pos (by rw [abs_of_neg (by linarith)]; linarith)
      positivity
    · have ht : 1 < -x := by linarith
      have e : f i.c x = uu i.c (-x) := by
        unfold f uu; rw [abs_of_neg (by linarith), neg_neg]
      rw [e, uu_eq W ht]
      exact mul_le_of_le_one_right (mul_pos (kap_pos W) hc).le
        (exp_le_one_iff.mpr (by linarith [Dt_nonneg W ht]))
  · refine Or.inl (Or.inr ⟨f_left_ge i hx, ?_⟩)
    unfold f
    have : log |x| < 0 := log_neg (abs_pos.mpr (by linarith)) (by rw [abs_of_neg (by linarith)]; linarith)
    exact mul_neg_of_pos_of_neg (by positivity) this

/-- `ν` is supported by `K`. -/
lemma nu_K : nuF i h (K w i.c i.a i.b)ᶜ = 0 := by
  have hKm : MeasurableSet (K w i.c i.a i.b) :=
    (measurableSet_Iic.union measurableSet_Ico).union measurableSet_Ioc
  rw [nu_zero, Measure.map_apply (measurable_f _) hKm.compl]
  have h1 := A.mu_ae
  have h2 : ∀ᵐ x ∂(muT i h), x ≠ -1 := A.mu_ac.ae_le (show ∀ᵐ x : ℝ, x ≠ -1 by
    rw [ae_iff]; simp)
  refine ⟨?_, ?_⟩
  · rw [← compl_compl (K w i.c i.a i.b)ᶜ, ← mem_ae_iff]
    filter_upwards [h1] with x hx
    rw [compl_compl]; exact Or.inl (Or.inl (mem_Iic.mpr hx.le))
  · rw [← compl_compl (f i.c ⁻¹' (K w i.c i.a i.b)ᶜ), ← mem_ae_iff]
    filter_upwards [h1, h2] with x hx hx1
    exact fun hcon => hcon (f_mem_Y hx hx1)

/-- `ν` is ergodic. -/
theorem nu_erg : Ergodic (f i.c) (nuF i h) := by
  refine ⟨A.nu_inv, ⟨fun E hE hinv => ?_⟩⟩
  set B : Set ℝ := (fun y => -xi i.b y) ⁻¹' E with hB
  have hBm : MeasurableSet B := measurable_mxi _ hE
  have hiter : ∀ x, f i.c (f i.c x) ∈ E ↔ x ∈ E := fun x => by
    have h1 : ∀ z, f i.c z ∈ E ↔ z ∈ E := fun z => by
      conv_rhs => rw [← hinv]
      rfl
    rw [h1, h1]
  obtain ⟨t₁, t₂, R⟩ := A.R
  have hz : ∀ D : Set ℝ, MeasurableSet D → f i.c ⁻¹' D = D →
      volume ((fun y => -xi i.b y) ⁻¹' D ∩ Ioo 0 1) = 0 → nuF i h D = 0 := by
    intro D hD hDi h0
    have h1 : muT i h D = 0 := by
      rw [mu_apply hD]
      refine m0_ac ?_
      rwa [Measure.restrict_apply (measurable_mxi _ hD)]
    rw [nu_zero, Measure.map_apply (measurable_f _) hD, hDi]
    exact ⟨h1, h1⟩
  rcases A.erg B hBm (A.ae_dom.mono fun y hy => by
      change -xi i.b (Fm i y) ∈ E ↔ -xi i.b y ∈ E
      rw [(R.F_mem hy).2]; exact hiter _) with h1 | h1
  · have h2 := hz E hE hinv h1
    rw [eventuallyConst_set']
    exact Or.inl (ae_eq_empty.mpr h2)
  · have h2 := hz Eᶜ hE.compl (by rw [preimage_compl, hinv]) h1
    rw [eventuallyConst_set']
    exact Or.inr (ae_eq_univ.mpr h2)

end AtCrisis

end Crisis
