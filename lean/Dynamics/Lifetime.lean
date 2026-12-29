import Dynamics.HoleSize
import Dynamics.Density

/-!
# Theorem 14: the mean lifetime below the crisis
-/

open Real Set Transfer MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t s q : ℝ}

/-- The first time at which the orbit of `x` is in `(-b, -a)`; it is `∞` if there is none. -/
def hit (c a b x : ℝ) : ℝ≥0∞ := ⨅ n : ℕ, ⨅ _ : (f c)^[n] x ∈ Ioo (-b) (-a), (n : ℝ≥0∞)

namespace IsSys

variable {i : Idx w t₀ cs cm} {S : Sys} {t₁ t₂ : ℝ} (R : IsSys i S t₁ t₂)
include R

lemma hit_eq {θ ρ : ℝ} (G : Good S 0.981 θ ρ) {n : ℕ} {y : ℝ} (hy : y ∈ Surv S (Fm i) n)
    (hy' : y ∉ Surv S (Fm i) (n + 1)) (h1 : ∀ n, (f i.c)^[n] (-xi i.b y) ≠ -1)
    (h2 : ∀ n, (f i.c)^[n] (-xi i.b y) ≠ -i.b) :
    hit i.c i.a i.b (-xi i.b y) = 2 * ∑' k, (Surv S (Fm i) k).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  have hanti : Antitone (Surv S (Fm i)) := antitone_nat_of_succ_le fun n => G.surv_anti (Fm i) n
  have hmem : ∀ k, y ∈ Surv S (Fm i) k ↔ k ≤ n := fun k =>
    ⟨fun h => by by_contra hk; exact hy' (hanti (by omega) h), fun h => hanti h hy⟩
  have hsum : ∑' k, (Surv S (Fm i) k).indicator (fun _ => (1 : ℝ≥0∞)) y = n + 1 := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
      rw [indicator_of_notMem]
      rw [hmem]; rw [Finset.mem_range] at hk; omega]
    rw [Finset.sum_congr rfl fun k hk => indicator_of_mem ((hmem k).mpr (by
      rw [Finset.mem_range] at hk; omega)) _]
    simp
  rw [hsum]
  apply le_antisymm
  · have h3 := R.exit hy hy' (h1 _)
    have h4 : (f i.c)^[2 * (n + 1)] (-xi i.b y) ∈ Ioo (-i.b) (-i.a) :=
      ⟨lt_of_le_of_ne h3.1 (Ne.symm (h2 _)), by linarith [h3.2, a_lt_beta i]⟩
    refine (iInf₂_le (2 * (n + 1)) h4).trans (le_of_eq ?_)
    push_cast; ring
  · refine le_iInf₂ fun m hm => ?_
    have h3 : 2 * (n + 1) ≤ m := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j, hj⟩ := Nat.even_or_odd' m
      have hjn : j ≤ n := by omega
      obtain ⟨m1, e⟩ := R.orbit j y ((hmem j).mpr hjn)
      have h4 := lt_xi i.b_pos m1
      rcases hj with rfl | rfl
      · rw [← e] at hm
        linarith [hm.1]
      · rw [Function.iterate_succ_apply', ← e] at hm
        have := f_left_ge i (by linarith : -xi i.b ((Fm i)^[j] y) < -i.b)
        linarith [hm.2]
    exact_mod_cast h3

end IsSys

/-- The measure of an image under `-ξ`. -/
lemma volume_image (i : Idx w t₀ cs cm) {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    volume ((fun y => -xi i.b y) '' A) = ∫⁻ y in A, ENNReal.ofReal (2 * y * xi i.b y ^ 2 / i.b) := by
  have hb := i.b_pos
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun y hy => (hasDerivAt_xi (b := i.b) (hs hy)).neg.hasDerivWithinAt) (fun x hx y hy e => by
      have h1 := eta_xi hb ⟨(hs hx).1.le, (hs hx).2⟩
      have h2 := eta_xi hb ⟨(hs hy).1.le, (hs hy).2⟩
      have h3 : xi i.b x = xi i.b y := by
        have : -xi i.b x = -xi i.b y := e
        linarith
      rw [← h1, ← h2, h3]) fun _ => 1
  simp only [setLIntegral_one, mul_one] at h
  have e : (-xi i.b) = fun y => -xi i.b y := rfl
  rw [← e, h]
  refine setLIntegral_congr_fun hA fun y hy => ?_
  have : 0 ≤ 2 * y * xi i.b y ^ 2 / i.b := by
    have := (hs hy).1
    positivity
  simp only [abs_neg, abs_of_nonneg this]

set_option maxHeartbeats 2000000 in
/-- **Theorem 14.** Let `x` be uniformly distributed in `[-m₂, -m₁]` with `m₁ > b(c*)`. For `c < c*`
close to `c*` the mean time until the orbit enters `(-b, -a)` has the exact order `1/√(c* - c)`. -/
theorem lifetime_bounds (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    {as bs m₁ m₂ : ℝ} (Hs : IsCycle cs as bs) (hm1 : bs < m₁) (hm : m₁ < m₂) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < δ ∧ ∀ c a b, cs - δ < c → c < cs → IsCycle c a b →
      ENNReal.ofReal (C₁ / √(cs - c)) ≤
        (∫⁻ x in Icc (-m₂) (-m₁), hit c a b x) / ENNReal.ofReal (m₂ - m₁) ∧
      (∫⁻ x in Icc (-m₂) (-m₁), hit c a b x) / ENNReal.ofReal (m₂ - m₁) ≤
        ENNReal.ofReal (C₂ / √(cs - c)) := by
  have hcs0 := hcs.1
  have N : CrisisNum cs := crisisNum W T0 hcs C
  have hbs0 : 0 < bs := Hs.a_pos.trans Hs.a_lt_b
  have hbs1 := Hs.b_lt_one
  have hbs8 : 0.82576 ≤ bs := (⟨W, T0, hcs, C, hcs0, le_rfl, Hs⟩ : Sub w t₀ cs cs as bs).b_ge
  have hcm : cs / 2 ∈ Ioc 0 cs := ⟨by linarith, by linarith⟩
  obtain ⟨ρ, η, hρ, hη, huni⟩ := uniform (w := w) W T0 hcs hcm
  obtain ⟨K, hK, δ₁, hδ₁, hbd⟩ := b_diff W T0 hcs C Hs
  -- a fixed interval in the coordinate `y`
  have hu0 := eta_memO hbs0 hm1
  have huV := eta_lt hbs0 hm1.le hm
  have hV1 := eta_memO hbs0 (hm1.trans hm)
  set u := eta bs m₁ with hu
  set v := (u + eta bs m₂) / 2 with hv
  have huv : u < v := by rw [hv]; linarith
  have hvV : v < eta bs m₂ := by rw [hv]; linarith
  have hv1 : v < 1 := hvV.trans hV1.2
  have hbv : bs < m₂ * (1 - v ^ 2) := by
    have h1 := eta_sq hbs0 (hm1.trans hm).le
    have h2 : v ^ 2 < eta bs m₂ ^ 2 := by
      have : 0 < v := by linarith [hu0.1]
      gcongr
    rw [h1] at h2
    have hm0 : 0 < m₂ := by linarith
    have h3 : bs / m₂ < 1 - v ^ 2 := by linarith
    rw [div_lt_iff₀ hm0] at h3; linarith
  -- the constants of the abstract theorem
  set B := 2 / (v - u) + 1 + 2 * 0.995 / ρ / 0.005 with hB
  have hvu : 0 < v - u := by linarith
  have hB0 : 0 ≤ B := by positivity
  have hB1 : 0.995 * B + 2 * 0.995 / ρ < B := by
    have h1 : 2 * 0.995 / ρ / 0.005 * 0.005 = 2 * 0.995 / ρ := by field_simp
    have h2 : 0 < 2 / (v - u) := by positivity
    rw [hB]; nlinarith
  obtain ⟨h₀, D₁, D₂, hh₀, hD₁, hD₂, hlife⟩ := Transfer.lifetime (r := 0.981) (θ := 0.995) (ρ := ρ)
    (by norm_num) hη hB0 hB1 (δ₀ := 0.1) ⟨by norm_num, by norm_num⟩
  set K' := K + 20 with hK'
  set A := eta bs m₂ with hA
  -- the constants of the theorem
  refine ⟨2 * u * (D₁ * (v - u) / (40 * √K')) / (m₂ - m₁),
    2 * (4 * m₂ ^ 2) * (D₂ / (0.02 * √2)) / (m₂ - m₁),
    min δ₁ (min (cs / 2) (min ((m₁ - bs) / K) (min ((m₂ * (1 - v ^ 2) - bs) / K)
      (min (0.005 / K') ((h₀ / 40) ^ 2 / K'))))), ?_, ?_, ?_, ?_⟩
  · have : 0 < m₂ - m₁ := by linarith
    have := hu0.1; positivity
  · have : 0 < m₂ - m₁ := by linarith
    have : 0 < m₂ := by linarith
    positivity
  · have : 0 < m₁ - bs := by linarith
    have : 0 < m₂ * (1 - v ^ 2) - bs := by linarith
    positivity
  intro c a b hc1 hc2 H
  set ε := cs - c with hε
  have hε0 : 0 < ε := by linarith
  have hε' : ε < min δ₁ (min (cs / 2) (min ((m₁ - bs) / K) (min ((m₂ * (1 - v ^ 2) - bs) / K)
      (min (0.005 / K') ((h₀ / 40) ^ 2 / K'))))) := by linarith
  simp only [lt_min_iff] at hε'
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hε'
  have hK'0 : 0 < K' := by positivity
  rw [lt_div_iff₀ hK] at g3 g4
  rw [lt_div_iff₀ hK'0] at g5 g6
  have hc0 : 0 < c := by linarith
  obtain ⟨hbl, hbu⟩ := hbd c a b hc0 hc2.le g1.le H
  let i : Idx w t₀ cs (cs / 2) := ⟨c, a, b, ⟨W, T0, hcs, C, hc0, hc2.le, H⟩, by linarith⟩
  have hb0 : 0 < b := i.b_pos
  have hb1 := H.b_lt_one
  obtain ⟨S, t₁, t₂, R⟩ := exists_isSys i
  obtain ⟨G, hP⟩ := huni i S t₁ t₂ R
  have hF : ∀ k, ∀ y ∈ Ioo (0 : ℝ) 1, Fm i (S.σ k y) = y := fun k y hy => R.fwd k y hy
  have hFm := measurable_Fm i
  -- the hole
  have hβs : beta w cs = bs := C.cycle_eq W T0 hcs0 Hs
  have d1 : 2 * ε ≤ b - beta w c := by
    have := beta_diff_lower W N hc0 hc2.le; linarith
  have d2 : b - beta w c ≤ K' * ε := by
    have := beta_diff_upper W N (by linarith) hc2.le
    rw [hK']; linarith
  obtain ⟨s1, s2, s3, s4⟩ := hole_size i (by change 0.1 ≤ c; linarith [N.lo]) R.h1 R.h1' R.h2 R.e1 R.e2
    (by change b - beta w c ≤ 0.005; linarith)
  change 0.02 * √(b - beta w c) ≤ eta b t₂ - eta b t₁ at s1
  change eta b t₂ - eta b t₁ ≤ 40 * √(b - beta w c) at s2
  have eH : S.p 2 - S.q 1 = eta b t₂ - eta b t₁ := by rw [R.p, R.q]; rfl
  have sε : 0 < √ε := sqrt_pos.mpr hε0
  have s1' : 0.02 * √2 * √ε ≤ S.p 2 - S.q 1 := by
    rw [eH]; refine le_trans ?_ s1
    rw [mul_assoc, ← sqrt_mul (by norm_num)]
    have := sqrt_le_sqrt d1
    linarith
  have s2' : S.p 2 - S.q 1 ≤ 40 * √K' * √ε := by
    rw [eH]; refine s2.trans ?_
    rw [mul_assoc, ← sqrt_mul hK'0.le]
    have := sqrt_le_sqrt d2
    linarith
  have hHpos : 0 < S.p 2 - S.q 1 := lt_of_lt_of_le (by positivity) s1'
  have hHle : S.p 2 - S.q 1 ≤ h₀ := by
    refine s2'.trans ?_
    rw [mul_assoc, ← sqrt_mul hK'0.le]
    have h1 : √(K' * ε) ≤ h₀ / 40 := by
      rw [sqrt_le_left (by positivity)]; linarith
    linarith
  have hq1 : (0.1 : ℝ) ≤ S.q 1 := by rw [R.q]; exact s3
  have hp2 : S.p 2 ≤ 1 - 0.1 := by rw [R.p]; exact s4.trans (by norm_num)
  have hlife' := hlife S G hP hHpos hHle hq1 hp2
  -- the two test functions
  have cone1 : Cone B fun _ => 1 := ⟨Nice.const 1, fun _ _ => zero_le_one, (VB.const 1 _).mono (by
    simp only [mass, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; exact hB0)⟩
  set φ : ℝ → ℝ := (Icc u v).indicator fun _ => 1 with hφ
  have hIcc : Icc u v ⊆ Ioo 0 1 := fun y hy => ⟨hu0.1.trans_le hy.1, hy.2.trans_lt hv1⟩
  have hφn : Nice φ := (Nice.const 1).indicator measurableSet_Icc
  have hφm : mass φ = v - u := by
    unfold mass
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hφ,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hIcc, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hvu.le, smul_eq_mul, mul_one]
  have cone2 : Cone B φ := by
    refine ⟨hφn, fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x, ?_⟩
    have hvb : VB φ (Ioo 0 1) 2 := VB.indicator u v _
    refine hvb.mono ?_
    rw [hφm, hB]
    have : 2 / (v - u) * (v - u) = 2 := by field_simp
    have : 0 ≤ (1 + 2 * 0.995 / ρ / 0.005) * (v - u) := by positivity
    nlinarith
  obtain ⟨sum1, -, up1⟩ := hlife' _ cone1
  obtain ⟨sum2, lo2, -⟩ := hlife' _ cone2
  have m1 : mass (fun _ => (1 : ℝ)) = 1 := by simp [mass]
  rw [m1, mul_one] at up1
  rw [hφm] at lo2
  -- the lifetime as a sum over the survivors
  set Pk : ℕ → Set ℝ := fun k => (fun x => eta b (-x)) ⁻¹' Surv S (Fm i) k with hPk
  have hPkm : ∀ k, MeasurableSet (Pk k) := fun k =>
    (measurable_eta.comp measurable_neg) (measurableSet_surv hFm k)
  have hbm1 : b < m₁ := by linarith
  have hsum : ∫⁻ x in Icc (-m₂) (-m₁), hit c a b x =
      2 * ∑' k, volume (Icc (-m₂) (-m₁) ∩ Pk k) := by
    have hNv : volume (⋂ n, Surv S (Fm i) n) = 0 := by
      have h1 : Tendsto (fun n => volume (Surv S (Fm i) n)) atTop (𝓝 0) := by
        simp only [G.volume_surv hFm hF]
        have := (ENNReal.continuous_ofReal.tendsto 0).comp sum1.tendsto_atTop_zero
        simpa [Function.comp_def] using this
      exact le_antisymm (ge_of_tendsto' h1 fun n => measure_mono (iInter_subset _ n)) bot_le
    have hN' := null_xi i hNv ((iInter_subset _ 0))
    have hE : volume {x | ∃ n, (f c)^[n] x ∈ ({-1, -b} : Set ℝ)} = 0 := by
      have : {x | ∃ n, (f c)^[n] x ∈ ({-1, -b} : Set ℝ)} = ⋃ n, (f c)^[n] ⁻¹' {-1, -b} := by
        ext x; simp
      rw [this]
      exact measure_iUnion_null fun n =>
        preimage_iterate_null W hc0 ((Set.toFinite _).measure_zero _) n
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (-m₂) (-m₁))), hit c a b x =
        2 * ∑' k, (Pk k).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN', measure_eq_zero_iff_ae_notMem.mp hE]
        with x k1 k2 hx
      have k2' : ∀ n, (f c)^[n] x ≠ -1 ∧ (f c)^[n] x ≠ -b := fun n =>
        ⟨fun h => k2 ⟨n, Or.inl h⟩, fun h => k2 ⟨n, Or.inr h⟩⟩
      have hxb : b < -x := by linarith [hx.2]
      have hy01 : eta b (-x) ∈ Ioo (0 : ℝ) 1 := eta_memO hb0 hxb
      have hxy : -xi b (eta b (-x)) = x := by rw [xi_eta hb0 hxb.le, neg_neg]
      have hyN : eta b (-x) ∉ ⋂ n, Surv S (Fm i) n := fun h => k1 ⟨_, h, hxy⟩
      obtain ⟨n, hn, hn'⟩ : ∃ n, eta b (-x) ∈ Surv S (Fm i) n ∧
          eta b (-x) ∉ Surv S (Fm i) (n + 1) := by
        by_contra h
        push Not at h
        refine hyN (mem_iInter.mpr fun n => ?_)
        induction n with
        | zero => exact hy01
        | succ n ih => exact h n ih
      have h1 := R.hit_eq G hn hn' (by
        intro n; change (f c)^[n] (-xi b (eta b (-x))) ≠ -1; rw [hxy]; exact (k2' n).1) (by
        intro n; change (f c)^[n] (-xi b (eta b (-x))) ≠ -b; rw [hxy]; exact (k2' n).2)
      change hit c a b (-xi b (eta b (-x))) = _ at h1
      rw [hxy] at h1
      rw [h1]; rfl
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (Measurable.tsum fun k =>
      measurable_const.indicator (hPkm k)), lintegral_tsum fun k =>
        (measurable_const.indicator (hPkm k)).aemeasurable]
    congr 1
    refine tsum_congr fun k => ?_
    rw [lintegral_indicator (hPkm k), setLIntegral_one, Measure.restrict_apply (hPkm k), inter_comm]
  have hm0 : 0 < m₂ := by linarith
  have hmm : 0 < m₂ - m₁ := by linarith
  -- comparison of the measures
  have lower : ∀ k, ENNReal.ofReal (u * mass (S.P^[k] φ)) ≤ volume (Icc (-m₂) (-m₁) ∩ Pk k) := by
    intro k
    have hs := measurableSet_surv (S := S) hFm k
    have hA := hs.inter (measurableSet_Icc (a := u) (b := v))
    have hAs : Surv S (Fm i) k ∩ Icc u v ⊆ Ioo 0 1 := inter_subset_right.trans hIcc
    have h1 : (fun y => -xi i.b y) '' (Surv S (Fm i) k ∩ Icc u v) ⊆ Icc (-m₂) (-m₁) ∩ Pk k := by
      rintro _ ⟨y, hy, rfl⟩
      have hy01 := hAs hy
      have e1 : eta b (xi b y) = y := eta_xi hb0 ⟨hy01.1.le, hy01.2⟩
      have h2 : m₁ ≤ xi b y := by
        by_contra hcon; push Not at hcon
        have h3 := eta_lt hb0 (xi_pos hb0 ⟨hy01.1.le, hy01.2⟩) hcon
        rw [e1] at h3
        have h4 : eta b m₁ ≤ u := by
          rw [hu]; unfold eta; apply sqrt_le_sqrt
          have : 0 < m₁ := by linarith
          have : bs / m₁ ≤ b / m₁ := by gcongr
          linarith
        linarith [hy.2.1]
      have h3 : xi b y ≤ m₂ := by
        have h4 : 0 < 1 - v ^ 2 := by nlinarith [hu0.1]
        have h5 : 1 - v ^ 2 ≤ 1 - y ^ 2 := by have := hy.2.2; have := hy01.1; gcongr
        unfold xi
        rw [div_le_iff₀ (by linarith)]
        have : m₂ * (1 - v ^ 2) ≤ m₂ * (1 - y ^ 2) := by gcongr
        linarith
      refine ⟨⟨by change -m₂ ≤ -xi b y; linarith, by change -xi b y ≤ -m₁; linarith⟩, ?_⟩
      change eta b (- -xi b y) ∈ Surv S (Fm i) k
      rw [neg_neg, e1]; exact hy.1
    refine le_trans ?_ (measure_mono h1)
    rw [volume_image i hA hAs, G.mass_surv hFm hF k φ hφn, hφ, setIntegral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, ENNReal.ofReal_mul hu0.1.le,
      ENNReal.ofReal_toReal ((measure_mono hAs).trans_lt (by simp)).ne, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy01 := hAs hy
    have h2 : b ≤ xi b y := xi_pos hb0 ⟨hy01.1.le, hy01.2⟩
    change u ≤ 2 * y * xi b y ^ 2 / b
    rw [le_div_iff₀ hb0]
    have h3 : b ^ 2 ≤ xi b y ^ 2 := by gcongr
    have hb8 : 0.82576 ≤ b := i.sub.b_ge
    have hub := mul_pos hu0.1 hb0
    calc u * b ≤ 2 * u * b ^ 2 := by
          have : u * b * (1 / 2) ≤ u * b * b := by gcongr; linarith
          linarith [show 2 * u * b ^ 2 = 2 * (u * b * b) by ring]
      _ ≤ 2 * y * xi b y ^ 2 := by
          have := hy.2.1; have := hu0.1; have := hy01.1
          gcongr
  have upper : ∀ k, volume (Icc (-m₂) (-m₁) ∩ Pk k) ≤
      ENNReal.ofReal (4 * m₂ ^ 2 * mass (S.P^[k] fun _ => 1)) := by
    intro k
    have hs := measurableSet_surv (S := S) hFm k
    have hA := hs.inter ((measurable_xi (b := b)) (measurableSet_Iic (a := m₂)))
    have hAs : Surv S (Fm i) k ∩ xi b ⁻¹' Iic m₂ ⊆ Ioo 0 1 := inter_subset_left.trans (G.surv_sub k)
    have h1 : Icc (-m₂) (-m₁) ∩ Pk k ⊆ (fun y => -xi i.b y) '' (Surv S (Fm i) k ∩ xi b ⁻¹' Iic m₂) := by
      rintro x ⟨hx, hx'⟩
      have hxb : b < -x := by linarith [hx.2]
      have e1 : xi b (eta b (-x)) = -x := xi_eta hb0 hxb.le
      refine ⟨eta b (-x), ⟨hx', ?_⟩, ?_⟩
      · change xi b (eta b (-x)) ≤ m₂; rw [e1]; linarith [hx.1]
      · change -xi b (eta b (-x)) = x; rw [e1, neg_neg]
    refine (measure_mono h1).trans ?_
    rw [volume_image i hA hAs, ENNReal.ofReal_mul (by positivity), ← G.volume_surv hFm hF k]
    refine le_trans ?_ (mul_le_mul_right (measure_mono (inter_subset_left (t := xi b ⁻¹' Iic m₂))) _)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hA fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy01 := hAs hy
    have h2 : xi b y ≤ m₂ := hy.2
    have h0 : b ≤ xi b y := xi_pos hb0 ⟨hy01.1.le, hy01.2⟩
    change 2 * y * xi b y ^ 2 / b ≤ 4 * m₂ ^ 2
    rw [div_le_iff₀ hb0]
    have h3 : 2 * y * xi b y ^ 2 ≤ 2 * 1 * m₂ ^ 2 := by
      have := hy01.1; have := hy01.2; have : 0 ≤ xi b y := by linarith
      gcongr
    nlinarith [sq_nonneg m₂]
  rw [hsum]
  have hnn1 : ∀ k, 0 ≤ mass (S.P^[k] fun _ => 1) := fun k =>
    mass_nonneg (G.nice_iter cone1.nice k) (G.nonneg_iter cone1.nonneg k)
  have hnn2 : ∀ k, 0 ≤ mass (S.P^[k] φ) := fun k =>
    mass_nonneg (G.nice_iter hφn k) (G.nonneg_iter cone2.nonneg k)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  constructor
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hmm)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by have := hu0.1; positivity)]
    calc _ ≤ ENNReal.ofReal (2 * ∑' k, u * mass (S.P^[k] φ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left]
          have h1 : D₁ * (v - u) / (40 * √K' * √ε) ≤ ∑' k, mass (S.P^[k] φ) := by
            refine le_trans ?_ lo2
            gcongr
          have h2 : 2 * u * (D₁ * (v - u) / (40 * √K')) / (m₂ - m₁) / √ε * (m₂ - m₁) =
              2 * (u * (D₁ * (v - u) / (40 * √K' * √ε))) := by field_simp
          rw [h2]
          have := hu0.1; gcongr
      _ = 2 * ∑' k, ENNReal.ofReal (u * mass (S.P^[k] φ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), two, ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg hu0.1.le (hnn2 k)) (sum2.mul_left u)]
      _ ≤ _ := by gcongr with k; exact lower k
  · rw [ENNReal.div_le_iff (by simpa using hmm) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by positivity)]
    calc 2 * ∑' k, volume (Icc (-m₂) (-m₁) ∩ Pk k)
        ≤ 2 * ∑' k, ENNReal.ofReal (4 * m₂ ^ 2 * mass (S.P^[k] fun _ => 1)) := by
          gcongr with k; exact upper k
      _ = ENNReal.ofReal (2 * ∑' k, 4 * m₂ ^ 2 * mass (S.P^[k] fun _ => 1)) := by
          rw [ENNReal.ofReal_mul (by norm_num), two, ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (by positivity) (hnn1 k)) (sum1.mul_left _)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left]
          have h1 : ∑' k, mass (S.P^[k] fun _ => 1) ≤ D₂ / (0.02 * √2 * √ε) := by
            refine up1.trans ?_
            gcongr
          have h2 : 2 * (4 * m₂ ^ 2) * (D₂ / (0.02 * √2)) / (m₂ - m₁) / √ε * (m₂ - m₁) =
              2 * (4 * m₂ ^ 2 * (D₂ / (0.02 * √2 * √ε))) := by field_simp
          rw [h2]
          gcongr

end Crisis
