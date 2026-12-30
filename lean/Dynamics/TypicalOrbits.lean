module

public import Dynamics.InvariantMeasure

/-!
# Theorem 12: uniqueness and typical orbits
-/

@[expose] public section

open Real Set Transfer MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t s q : ℝ}

/-- The time average along the orbit of `x`. -/
def avg (c : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ψ ((f c)^[k] x)

namespace AtCrisis

variable {i : Idx w t₀ cs cs} {S : Sys} {h : ℝ → ℝ} (A : AtCrisis i S h)
include A

/-- Time averages of integrable functions. -/
lemma averages {ψ : ℝ → ℝ} (hψ : Integrable ψ (nuF i h)) :
    ∀ᵐ x ∂(nuF i h), Tendsto (fun n => avg i.c ψ n x) atTop (𝓝 (∫ x, ψ x ∂(nuF i h))) := by
  have := A.nu_prob
  obtain ⟨g, hg, hgψ⟩ := hψ.1
  have hgi : Integrable g (nuF i h) := hψ.congr hgψ
  have h1 := PointwiseErgodic.birkhoff A.nu_erg hgi hg.measurable
  have h2 : ∀ᵐ x ∂(nuF i h), ∀ n, ψ ((f i.c)^[n] x) = g ((f i.c)^[n] x) :=
    ae_all_iff.mpr fun n => (A.nu_inv.iterate n).quasiMeasurePreserving.ae_eq_comp hgψ
  rw [integral_congr_ae hgψ]
  filter_upwards [h1, h2] with x hx1 hx2
  refine hx1.congr fun n => ?_
  unfold avg birkhoffSum
  congr 1
  exact Finset.sum_congr rfl fun k _ => (hx2 k).symm

/-- `ν` is the only absolutely continuous invariant probability measure on `K`. -/
theorem unique (m : Measure ℝ) [IsProbabilityMeasure m] (hac : m ≪ volume)
    (hK : m (K w i.c i.a i.b)ᶜ = 0) (hinv : MeasurePreserving (f i.c) m m) : m = nuF i h := by
  have := A.nu_prob
  ext E hE
  set ψ : ℝ → ℝ := E.indicator fun _ => 1 with hψ
  have hψm : Measurable ψ := measurable_const.indicator hE
  have hψb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ E
    · rw [hψ, indicator_of_mem hx]; exact ⟨zero_le_one, le_rfl⟩
    · rw [hψ, indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩
  have hint : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable ψ μ := fun μ _ =>
    (integrable_const (1 : ℝ)).indicator hE
  have h1 := A.averages (hint _ inferInstance)
  have hval : ∀ μ : Measure ℝ, ∫ x, ψ x ∂μ = μ.real E := fun μ => by
    rw [hψ, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have h2 : ∀ᵐ x ∂m, Tendsto (fun n => avg i.c ψ n x) atTop (𝓝 ((nuF i h).real E)) := by
    rw [← hval]
    have h3 := hac.ae_le (A.ae_K h1)
    have h4 : ∀ᵐ x ∂m, x ∈ K w i.c i.a i.b := by rw [ae_iff]; exact hK
    filter_upwards [h3, h4] with x hx hxK using hx hxK
  have havgm : ∀ n, Measurable (avg i.c ψ n) := fun n => by
    unfold avg
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      hψm.comp ((measurable_f i.c).iterate k))
  have havgb : ∀ n x, ‖avg i.c ψ n x‖ ≤ 1 := fun n x => by
    unfold avg
    have h5 : 0 ≤ ∑ k ∈ Finset.range n, ψ ((f i.c)^[k] x) := Finset.sum_nonneg fun k _ => (hψb _).1
    have h6 : ∑ k ∈ Finset.range n, ψ ((f i.c)^[k] x) ≤ n := by
      calc _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hψb _).2
        _ = n := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [inv_mul_le_iff₀ this, mul_one]; exact h6
  have h3 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (havgm n).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun n => Eventually.of_forall (havgb n)) h2
  have h4 : ∀ n : ℕ, 0 < n → ∫ x, avg i.c ψ n x ∂m = m.real E := by
    intro n hn
    have hk : ∀ k ∈ Finset.range n, Integrable (fun x => ψ ((f i.c)^[k] x)) m := fun k _ =>
      (hinv.iterate k).integrable_comp_of_integrable (hint m inferInstance)
    unfold avg
    rw [integral_const_mul, integral_finsetSum _ hk]
    have h5 : ∀ k, ∫ x, ψ ((f i.c)^[k] x) ∂m = m.real E := fun k => by
      rw [← hval m, ← (hinv.iterate k).map_eq, integral_map ((measurable_f i.c).iterate k).aemeasurable
        hψm.aestronglyMeasurable, (hinv.iterate k).map_eq]
    simp only [h5, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h5 : m.real E = (nuF i h).real E := by
    rw [integral_const, probReal_univ, one_smul] at h3
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
    filter_upwards [eventually_gt_atTop 0] with n hn using (h4 n hn).symm
  exact (measureReal_eq_measureReal_iff).mp h5

omit A in
/-- Every open set that meets `K` meets it in a set of positive measure. -/
lemma K_open {U : Set ℝ} (hU : IsOpen U) (hne : (U ∩ K w i.c i.a i.b).Nonempty) :
    volume (U ∩ K w i.c i.a i.b) ≠ 0 := by
  obtain ⟨x, hxU, hxK⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have key : ∀ u v : ℝ, u < v → Ioo u v ⊆ U ∩ K w i.c i.a i.b → volume (U ∩ K w i.c i.a i.b) ≠ 0 :=
    fun u v huv hs h0 => by
      have := measure_mono_null hs h0
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this; linarith
  have hb : ∀ y, |y - x| < ε → y ∈ U := fun y hy => hball (by rwa [Metric.mem_ball, Real.dist_eq])
  rcases hxK with (hx | hx) | hx
  · refine key (x - ε) x (by linarith) fun y hy => ⟨hb y ?_, Or.inl (Or.inl ?_)⟩
    · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    · exact mem_Iic.mpr (hy.2.le.trans hx)
  · refine key x (min 0 (x + ε)) (lt_min hx.2 (by linarith)) fun y hy => ?_
    have h1 := lt_min_iff.mp hy.2
    refine ⟨hb y ?_, Or.inl (Or.inr ⟨hx.1.trans hy.1.le, h1.1⟩)⟩
    rw [abs_lt]; constructor <;> linarith [hy.1, h1.2]
  · refine key (max 0 (x - ε)) x (max_lt hx.1 (by linarith)) fun y hy => ?_
    have h1 := max_lt_iff.mp hy.1
    refine ⟨hb y ?_, Or.inr ⟨h1.1, hy.2.le.trans hx.2⟩⟩
    rw [abs_lt]; constructor <;> linarith [hy.2, h1.2]

/-- Almost every orbit enters a set of positive measure infinitely often. -/
lemma visits {E : Set ℝ} (hE : MeasurableSet E) (h0 : nuF i h E ≠ 0) :
    ∀ᵐ x ∂(nuF i h), ∃ᶠ n in atTop, (f i.c)^[n] x ∈ E := by
  have := A.nu_prob
  have h1 := A.averages ((integrable_const (1 : ℝ)).indicator hE)
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at h1
  have hpos : 0 < (nuF i h).real E := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  filter_upwards [h1] with x hx
  rw [Filter.Frequently]
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  -- the averages would tend to `0`
  have h2 : Tendsto (fun n => avg i.c (E.indicator fun _ => 1) n x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * N) atTop (𝓝 (0 * N)) :=
      tendsto_inv_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h3
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h3
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
        indicator_nonneg (fun _ _ => zero_le_one) _)
    · unfold avg
      gcongr
      calc ∑ k ∈ Finset.range n, E.indicator (fun _ => (1 : ℝ)) ((f i.c)^[k] x)
          ≤ ∑ k ∈ Finset.range n, (Finset.range N : Set ℕ).indicator (fun _ => (1 : ℝ)) k := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k < N
            · rw [indicator_of_mem (show k ∈ (Finset.range N : Set ℕ) by simpa using hk)]
              exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
            · rw [indicator_of_notMem (hN k (not_lt.mp hk))]
              exact indicator_nonneg (fun _ _ => zero_le_one) _
        _ ≤ N := by
            rw [Finset.sum_indicator_eq_sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            have : (Finset.filter (fun k => k ∈ (Finset.range N : Set ℕ)) (Finset.range n)).card ≤ N := by
              refine (Finset.card_le_card (t := Finset.range N) fun k hk => ?_).trans
                (Finset.card_range N).le
              simpa using (Finset.mem_filter.mp hk).2
            exact_mod_cast this
  exact hpos.ne' (tendsto_nhds_unique hx h2)

/-- Almost every orbit is dense in `K`. -/
theorem dense : ∀ᵐ x ∂(nuF i h), ∀ U : Set ℝ, IsOpen U → (U ∩ K w i.c i.a i.b).Nonempty →
    ∃ᶠ n in atTop, (f i.c)^[n] x ∈ U := by
  have h1 : ∀ᵐ x ∂(nuF i h), ∀ B ∈ TopologicalSpace.countableBasis ℝ,
      (B ∩ K w i.c i.a i.b).Nonempty → ∃ᶠ n in atTop, (f i.c)^[n] x ∈ B := by
    rw [ae_ball_iff (TopologicalSpace.countable_countableBasis ℝ)]
    intro B hB
    by_cases hne : (B ∩ K w i.c i.a i.b).Nonempty
    · have hBo := TopologicalSpace.isOpen_of_mem_countableBasis hB
      have := A.visits hBo.measurableSet fun h0 => K_open hBo hne (A.K_null h0)
      filter_upwards [this] with x hx _ using hx
    · exact Eventually.of_forall fun x hcon => absurd hcon hne
  filter_upwards [h1] with x hx U hU hne
  obtain ⟨y, hyU, hyK⟩ := hne
  obtain ⟨B, hB, hyB, hBU⟩ :=
    (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open hyU hU
  exact (hx B hB ⟨y, hyB, hyK⟩).mono fun n hn => hBU hn

end AtCrisis

end Crisis
