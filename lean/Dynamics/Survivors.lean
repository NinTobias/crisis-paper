module

public import Dynamics.Holes

/-!
# The iterated transfer operator and the set of points that survive `n` steps
-/

@[expose] public section

open Set MeasureTheory Filter Topology

noncomputable section

namespace Transfer

variable {S : Sys} {r θ ρ : ℝ} {F : ℝ → ℝ}

/-- The union of the open branches. -/
def Sys.dom (S : Sys) : Set ℝ := ⋃ i, Ioo (S.p i) (S.q i)

/-- Points whose first `n` images stay in the branches. -/
def Surv (S : Sys) (F : ℝ → ℝ) : ℕ → Set ℝ
  | 0 => Ioo 0 1
  | n + 1 => S.dom ∩ F ⁻¹' Surv S F n

lemma measurableSet_dom : MeasurableSet S.dom := MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma measurableSet_surv (hF : Measurable F) : ∀ n, MeasurableSet (Surv S F n)
  | 0 => measurableSet_Ioo
  | n + 1 => measurableSet_dom.inter (hF (measurableSet_surv hF n))

/-- The time at which a point leaves the branches. -/
lemma exists_exit {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (h : y ∉ ⋂ n, Surv S F n) :
    ∃ n, y ∈ Surv S F n ∧ y ∉ Surv S F (n + 1) := by
  by_contra hcon
  push Not at hcon
  refine h (mem_iInter.mpr fun n => ?_)
  induction n with
  | zero => exact hy
  | succ n ih => exact hcon n ih

namespace Good

variable (G : Good S r θ ρ)
include G

lemma dom_sub : S.dom ⊆ Ioo 0 1 := iUnion_subset fun i => G.subO i

lemma surv_sub : ∀ n, Surv S F n ⊆ Ioo 0 1
  | 0 => subset_rfl
  | _ + 1 => inter_subset_left.trans G.dom_sub

lemma surv_anti (F : ℝ → ℝ) : ∀ n, Surv S F (n + 1) ⊆ Surv S F n
  | 0 => inter_subset_left.trans G.dom_sub
  | n + 1 => inter_subset_inter_right _ (preimage_mono (surv_anti F n))

lemma setIntegral_dom {φ : ℝ → ℝ} (h : Nice φ) :
    ∫ x in S.dom, φ x = (∫ x in S.p 0..S.q 0, φ x) + (∫ x in S.p 1..S.q 1, φ x) +
      ∫ x in S.p 2..S.q 2, φ x := by
  obtain ⟨o0, o1, o2⟩ := G.order
  have hi : ∀ a b, IntegrableOn φ (Ioo a b) := fun a b => by
    rcases le_total a b with hab | hab
    · exact ((h.ii a b).1).mono_set Ioo_subset_Ioc_self
    · rw [Ioo_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty
  have e : ∀ i, ∫ x in S.p i..S.q i, φ x = ∫ x in Ioo (S.p i) (S.q i), φ x := fun i => by
    rw [intervalIntegral.integral_of_le (G.lt i).le, integral_Ioc_eq_integral_Ioo]
  have hdom : S.dom = Ioo (S.p 0) (S.q 0) ∪ Ioo (S.p 1) (S.q 1) ∪ Ioo (S.p 2) (S.q 2) := by
    ext x; simp only [Sys.dom, mem_iUnion, Fin.exists_fin_succ, mem_union]
    simp [or_assoc]
  have d1 : Disjoint (Ioo (S.p 0) (S.q 0)) (Ioo (S.p 1) (S.q 1)) := by
    rw [Set.disjoint_left]; rintro x ⟨-, h1⟩ ⟨h2, -⟩; rw [G.q0] at h1; linarith
  have d2 : Disjoint (Ioo (S.p 0) (S.q 0) ∪ Ioo (S.p 1) (S.q 1)) (Ioo (S.p 2) (S.q 2)) := by
    rw [Set.disjoint_left]
    have := G.q1
    rintro x (⟨-, h1⟩ | ⟨-, h1⟩) ⟨h2, -⟩ <;> linarith
  rw [hdom, setIntegral_union d2 measurableSet_Ioo ((hi _ _).union (hi _ _)) (hi _ _),
    setIntegral_union d1 measurableSet_Ioo (hi _ _) (hi _ _), e, e, e]

/-- `P` is dual to the forward map, with the hole removed. -/
lemma duality_hole (hFm : Measurable F) (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y)
    {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    ∫ y in Ioo 0 1, ψ y * S.P φ y = ∫ x in S.dom, ψ (F x) * φ x := by
  have hn : Nice fun x => ψ (F x) * φ x := (hψ.comp hFm).mul hφ
  rw [G.setIntegral_dom hn, ← G.cv 0 _ hn, ← G.cv 1 _ hn, ← G.cv 2 _ hn,
    ← intervalIntegral.integral_add ((G.nice_term hn 0).ii _ _) ((G.nice_term hn 1).ii _ _),
    ← intervalIntegral.integral_add (((G.nice_term hn 0).add (G.nice_term hn 1)).ii _ _)
      ((G.nice_term hn 2).ii _ _), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_Ioo zero_le_one fun y hy => ?_
  rw [Good.P_eq]
  simp only [hF 0 y hy, hF 1 y hy, hF 2 y hy]; ring

/-- The mass of `Pⁿ φ` is the integral of `φ` over the surviving points. -/
theorem mass_surv (hFm : Measurable F) (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y) :
    ∀ n φ, Nice φ → mass (S.P^[n] φ) = ∫ x in Surv S F n, φ x := by
  intro n
  induction n with
  | zero =>
    intro φ _
    simp only [Function.iterate_zero, id, Surv, mass]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  | succ n ih =>
    intro φ hφ
    have hs := measurableSet_surv (S := S) hFm n
    have h1 : Nice ((Surv S F n).indicator fun _ => 1) := (Nice.const 1).indicator hs
    rw [Function.iterate_succ_apply, ih _ (G.nice_P hφ)]
    have h2 := G.duality_hole hFm hF hφ h1
    have e1 : ∀ s : Set ℝ, ∀ χ g : ℝ → ℝ, ∀ T : Set ℝ, MeasurableSet T →
        (∀ x, χ x = T.indicator (fun _ => 1) x) → ∫ x in s, χ x * g x = ∫ x in s ∩ T, g x := by
      intro s χ g T hT hχ
      rw [← setIntegral_indicator hT]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hχ]
      by_cases hx : x ∈ T
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    rw [e1 _ _ _ _ hs fun x => rfl, inter_eq_right.mpr (G.surv_sub n),
      e1 S.dom (fun x => (Surv S F n).indicator (fun _ => 1) (F x)) φ (F ⁻¹' Surv S F n) (hFm hs)
        fun x => rfl] at h2
    exact h2

lemma volume_surv (hFm : Measurable F) (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y) (n : ℕ) :
    volume (Surv S F n) = ENNReal.ofReal (mass (S.P^[n] fun _ => 1)) := by
  rw [G.mass_surv hFm hF n _ (Nice.const 1), setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    ENNReal.ofReal_toReal]
  exact ((measure_mono (G.surv_sub n)).trans_lt (by simp)).ne

/-- If the mass tends to zero, almost every point leaves the branches. -/
lemma volume_iInter_surv (hFm : Measurable F) (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y)
    (h0 : Tendsto (fun n => mass (S.P^[n] fun _ => 1)) atTop (𝓝 0)) :
    volume (⋂ n, Surv S F n) = 0 := by
  have h1 : Tendsto (fun n => volume (Surv S F n)) atTop (𝓝 0) := by
    simp only [G.volume_surv hFm hF]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa [Function.comp_def] using this
  exact le_antisymm (ge_of_tendsto' h1 fun n => measure_mono (iInter_subset _ n)) bot_le

end Good

end Transfer
