module

public import CrisisEntropy
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Preimages of null sets under `f_c` are null sets
-/

@[expose] public section

open Real Set MeasureTheory

noncomputable section

namespace Crisis

variable {w c : ℝ}

/-- If a differentiable injective map with nonzero derivative has a null image, the set is null. -/
lemma null_of_image {g g' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivAt g (g' x) x) (h0 : ∀ x ∈ s, g' x ≠ 0) (hi : InjOn g s)
    (hn : volume (g '' s) = 0) : volume s = 0 := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hs (fun x hx => (hd x hx).hasDerivWithinAt)
    hi fun _ => 1
  simp only [setLIntegral_one, mul_one, hn] at h1
  -- replace `g'` by the measurable function `deriv g`
  have h2 : ∫⁻ x in s, ENNReal.ofReal |deriv g x| = 0 := by
    rw [h1]
    exact setLIntegral_congr_fun hs fun x hx => by simp only [(hd x hx).deriv]
  rw [lintegral_eq_zero_iff (by exact (continuous_abs.measurable.comp (measurable_deriv g)).ennreal_ofReal)] at h2
  have h3 : ∀ᵐ x ∂(volume.restrict s), False := by
    filter_upwards [h2, ae_restrict_mem hs] with x hx hxs
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    exact h0 x hxs (by rw [← (hd x hxs).deriv]; exact abs_nonpos_iff.mp hx)
  rw [ae_iff] at h3
  simpa using h3

lemma measurable_f (c : ℝ) : Measurable (f c) := by unfold f; fun_prop

lemma deriv_ne (W : IsOmega w) (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) (hx' : x ≠ -(1 / w)) :
    c * exp x * (log |x| + 1 / x) ≠ 0 := by
  have := (crit_iff W hc hx).not.mpr hx'
  rwa [(hasDerivAt_f_ne c hx).deriv] at this

theorem preimage_null (W : IsOmega w) (hc : 0 < c) {s : Set ℝ} (hs : volume s = 0) :
    volume (f c ⁻¹' s) = 0 := by
  obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null (preimage_mono hst) ?_
  have hw : 0 < 1 / w := one_div_pos.mpr W.pos
  have key : ∀ I : Set ℝ, MeasurableSet I → InjOn (f c) I → (∀ x ∈ I, x ≠ 0 ∧ x ≠ -(1 / w)) →
      volume (f c ⁻¹' t ∩ I) = 0 := by
    intro I hI hinj hne
    refine null_of_image ((measurable_f c ht).inter hI)
      (fun x hx => hasDerivAt_f_ne c (hne x hx.2).1) (fun x hx => deriv_ne W hc (hne x hx.2).1 (hne x hx.2).2)
      (hinj.mono inter_subset_right) (measure_mono_null ?_ ht0)
    rintro _ ⟨x, hx, rfl⟩; exact hx.1
  have h1 := key (Iio (-(1 / w))) measurableSet_Iio
    ((f_mono_left W hc).injOn.mono Iio_subset_Iic_self) fun x hx => by
      have : x < -(1 / w) := hx
      exact ⟨by linarith, by linarith⟩
  have h2 := key (Ioo (-(1 / w)) 0) measurableSet_Ioo
    ((f_anti_mid W hc).injOn.mono Ioo_subset_Ico_self) fun x hx => ⟨hx.2.ne, hx.1.ne'⟩
  have h3 := key (Ioi 0) measurableSet_Ioi (f_mono_right hc).injOn fun x hx => by
    have : 0 < x := hx
    exact ⟨this.ne', by linarith⟩
  have h4 : volume ({-(1 / w), 0} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_union_null
    (measure_union_null h1 h2) h3) h4)
  rcases lt_trichotomy x (-(1 / w)) with h | h | h
  · exact Or.inl (Or.inl (Or.inl ⟨hx, h⟩))
  · exact Or.inr (Or.inl h)
  rcases lt_trichotomy x 0 with h' | h' | h'
  · exact Or.inl (Or.inl (Or.inr ⟨hx, h, h'⟩))
  · exact Or.inr (Or.inr h')
  · exact Or.inl (Or.inr ⟨hx, h'⟩)

theorem preimage_iterate_null (W : IsOmega w) (hc : 0 < c) {s : Set ℝ} (hs : volume s = 0) :
    ∀ n, volume ((f c)^[n] ⁻¹' s) = 0
  | 0 => hs
  | n + 1 => by
    rw [Function.iterate_succ, preimage_comp]
    exact preimage_null W hc (preimage_iterate_null W hc hs n)

/-- Almost no orbit meets a given null set. -/
lemma hits_null (W : IsOmega w) (hc : 0 < c) {s : Set ℝ} (hs : volume s = 0) :
    volume {x | ∃ n, (f c)^[n] x ∈ s} = 0 := by
  have : {x | ∃ n, (f c)^[n] x ∈ s} = ⋃ n, (f c)^[n] ⁻¹' s := by ext x; simp
  rw [this]
  exact measure_iUnion_null fun n => preimage_iterate_null W hc hs n

end Crisis
