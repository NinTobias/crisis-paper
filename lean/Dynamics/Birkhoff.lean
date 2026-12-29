import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# The pointwise ergodic theorem

Birkhoff's theorem for ergodic measure-preserving maps of a probability space, proved from the
maximal ergodic inequality.
-/

open MeasureTheory Filter Topology Set Finset

namespace PointwiseErgodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {g : α → ℝ}

/-- `max (0, S₁ g, …, Sₙ g)` for the Birkhoff sums `S_k g`. -/
noncomputable def maxSum (T : α → α) (g : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n + 1, x => max (maxSum T g n x) (birkhoffSum T g (n + 1) x)

omit [MeasurableSpace α] in
lemma maxSum_nonneg (n : ℕ) (x : α) : 0 ≤ maxSum T g n x := by
  induction n with
  | zero => simp [maxSum]
  | succ n ih => exact ih.trans (le_max_left _ _)

omit [MeasurableSpace α] in
lemma maxSum_mono (x : α) : Monotone fun n => maxSum T g n x :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

omit [MeasurableSpace α] in
lemma sum_le_maxSum {k n : ℕ} (h : k ≤ n) (x : α) : birkhoffSum T g k x ≤ maxSum T g n x := by
  refine le_trans ?_ (maxSum_mono x h)
  cases k with
  | zero => simp [maxSum]
  | succ k => exact le_max_right _ _

omit [MeasurableSpace α] in
lemma exists_eq_of_pos {n : ℕ} {x : α} (h : 0 < maxSum T g n x) :
    ∃ k < n, maxSum T g n x = birkhoffSum T g (k + 1) x := by
  induction n with
  | zero => simp [maxSum] at h
  | succ n ih =>
    rcases le_total (maxSum T g n x) (birkhoffSum T g (n + 1) x) with h1 | h1
    · exact ⟨n, n.lt_succ_self, max_eq_right h1⟩
    · have e : maxSum T g (n + 1) x = maxSum T g n x := max_eq_left h1
      rw [e] at h ⊢
      obtain ⟨k, hk, h2⟩ := ih h
      exact ⟨k, hk.trans n.lt_succ_self, h2⟩

lemma integrable_sum (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (birkhoffSum T g n) μ := by
  have : birkhoffSum T g n = fun x => ∑ k ∈ range n, g (T^[k] x) := rfl
  rw [this]
  exact integrable_finsetSum _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hg

lemma integrable_maxSum (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (maxSum T g n) μ := by
  induction n with
  | zero => simp [maxSum]
  | succ n ih => exact ih.sup (integrable_sum hT hg (n + 1))

/-- The maximal ergodic inequality. -/
lemma maximal (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) (hm : Measurable g) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < maxSum T g n x}, g x ∂μ := by
  have hM := integrable_maxSum hT hg n
  have hMT : Integrable (fun x => maxSum T g n (T x)) μ := hT.integrable_comp_of_integrable hM
  have meas : Measurable (maxSum T g n) := by
    clear hM hMT
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      refine ih.max ?_
      have : birkhoffSum T g (n + 1) = fun x => ∑ k ∈ range (n + 1), g (T^[k] x) := rfl
      rw [this]
      exact Finset.measurable_sum _ fun k _ => hm.comp (hT.measurable.iterate k)
  have hs : MeasurableSet {x | 0 < maxSum T g n x} := measurableSet_lt measurable_const meas
  have h1 : ∀ x ∈ {x | 0 < maxSum T g n x}, maxSum T g n x - maxSum T g n (T x) ≤ g x := by
    intro x hx
    obtain ⟨k, hk, e⟩ := exists_eq_of_pos hx
    rw [e, birkhoffSum_succ']
    linarith [sum_le_maxSum (T := T) (g := g) hk.le (T x)]
  have h2 := setIntegral_mono_on (hM.sub hMT).integrableOn hg.integrableOn hs h1
  refine le_trans ?_ h2
  have e1 : ∫ x in {x | 0 < maxSum T g n x}, maxSum T g n x ∂μ = ∫ x, maxSum T g n x ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact le_antisymm (not_lt.mp hx) (maxSum_nonneg n x)
  have e2 : ∫ x in {x | 0 < maxSum T g n x}, maxSum T g n (T x) ∂μ ≤ ∫ x, maxSum T g n (T x) ∂μ :=
    setIntegral_le_integral hMT (ae_of_all _ fun x => maxSum_nonneg n (T x))
  have e3 : ∫ x, maxSum T g n (T x) ∂μ = ∫ x, maxSum T g n x ∂μ := by
    have := integral_map (μ := μ) hT.measurable.aemeasurable (f := maxSum T g n)
      (by rw [hT.map_eq]; exact meas.aestronglyMeasurable)
    rw [hT.map_eq] at this; exact this.symm
  simp only [Pi.sub_apply]
  rw [integral_sub hM.integrableOn hMT.integrableOn, e1]
  linarith

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- If the mean is negative, the Birkhoff sums are bounded above almost everywhere. -/
lemma bddAbove_of_neg (hT : Ergodic T μ) (hg : Integrable g μ) (hm : Measurable g)
    (hneg : ∫ x, g x ∂μ < 0) : ∀ᵐ x ∂μ, BddAbove (range fun n => birkhoffSum T g n x) := by
  set B : Set α := {x | BddAbove (Set.range fun n => birkhoffSum T g n x)} with hB
  have ms : ∀ n, Measurable (birkhoffSum T g n) := fun n => by
    have : birkhoffSum T g n = fun x => ∑ k ∈ Finset.range n, g (T^[k] x) := rfl
    rw [this]
    exact Finset.measurable_sum _ fun k _ => hm.comp (hT.measurable.iterate k)
  have mB : MeasurableSet B := measurableSet_bddAbove_range ms
  have inv : T ⁻¹' B = B := by
    ext x
    simp only [hB, Set.mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨max 0 (g x + M), ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp
      | succ n =>
        refine le_trans ?_ (le_max_right _ _)
        simp only [birkhoffSum_succ']
        linarith [hM ⟨n, rfl⟩]
    · rintro ⟨M, hM⟩
      refine ⟨M - g x, ?_⟩
      rintro _ ⟨n, rfl⟩
      have := hM ⟨n + 1, rfl⟩
      simp only [birkhoffSum_succ'] at this
      simp only; linarith
  rcases hT.toPreErgodic.ae_empty_or_univ mB inv with h | h
  · exfalso
    -- the sums are unbounded almost everywhere, so the sets in `maximal` exhaust the space
    have h0 : ∀ᵐ x ∂μ, Tendsto (fun n => indicator {x | 0 < maxSum T g n x} g x) atTop (𝓝 (g x)) := by
      filter_upwards [h] with x hx
      have hx' : x ∉ B := by
        intro hxB
        have : (B x) = (∅ : Set α) x := hx
        exact (this ▸ hxB : (∅ : Set α) x)
      have : ∃ n, 0 < birkhoffSum T g n x := by
        by_contra hcon
        push Not at hcon
        exact hx' ⟨0, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
      obtain ⟨n, hn⟩ := this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm'
      rw [indicator_of_mem]
      exact hn.trans_le (sum_le_maxSum hm' x)
    have h1 := tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (F := fun n => indicator {x | 0 < maxSum T g n x} g) (f := g) (μ := μ) ?_ hg.abs ?_ h0
    · refine absurd (ge_of_tendsto' h1 fun n => ?_) (not_le.mpr hneg)
      have mm : Measurable (maxSum T g n) := by
        induction n with
        | zero => exact measurable_const
        | succ n ih => exact ih.max (ms (n + 1))
      rw [integral_indicator (measurableSet_lt measurable_const mm)]
      exact maximal hT.toMeasurePreserving hg hm n
    · intro n
      have mm : Measurable (maxSum T g n) := by
        induction n with
        | zero => exact measurable_const
        | succ n ih => exact ih.max (ms (n + 1))
      exact (hm.indicator (measurableSet_lt measurable_const mm)).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ {x | 0 < maxSum T g n x}
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; simp
  · filter_upwards [h] with x hx
    have : (B x) = (univ : Set α) x := hx
    exact (this.symm ▸ (mem_univ x) : B x)

lemma eventually_le (hT : Ergodic T μ) (hg : Integrable g μ) (hm : Measurable g) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * birkhoffSum T g n x ≤ ∫ x, g x ∂μ + ε := by
  set m := ∫ x, g x ∂μ
  have h1 := bddAbove_of_neg hT (g := fun x => g x - (m + ε / 2))
    (hg.sub (integrable_const _)) (hm.sub_const _) (by
      rw [integral_sub hg (integrable_const _)]; simp; linarith)
  filter_upwards [h1] with x ⟨M, hM⟩
  have h2 : ∀ n : ℕ, birkhoffSum T g n x ≤ n * (m + ε / 2) + M := fun n => by
    have := hM ⟨n, rfl⟩
    simp only [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at this
    simp only [birkhoffSum]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |M| / ε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have h3 : 2 * |M| / ε < n := hN.trans_le hnN
  rw [div_lt_iff₀ hε] at h3
  rw [inv_mul_le_iff₀ (by linarith)]
  nlinarith [h2 n, le_abs_self M]

/-- **Birkhoff's ergodic theorem** for ergodic maps of a probability space. -/
theorem birkhoff (hT : Ergodic T μ) (hg : Integrable g μ) (hm : Measurable g) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * birkhoffSum T g n x) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have h1 : ∀ᵐ x ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * birkhoffSum T g n x ≤ ∫ x, g x ∂μ + 1 / (k + 1 : ℝ) :=
    ae_all_iff.mpr fun k => eventually_le hT hg hm (by positivity)
  have h2 : ∀ᵐ x ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * birkhoffSum T (fun x => -g x) n x ≤ ∫ x, -g x ∂μ + 1 / (k + 1 : ℝ) :=
    ae_all_iff.mpr fun k => eventually_le hT hg.neg hm.neg (by positivity)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have := (hx1 k).and (hx2 k)
  rw [eventually_atTop] at this
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn.le
  rw [integral_neg] at a2
  have e : birkhoffSum T (fun x => -g x) n x = -birkhoffSum T g n x := by
    simp [birkhoffSum, Finset.sum_neg_distrib]
  rw [e, mul_neg] at a2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PointwiseErgodic
