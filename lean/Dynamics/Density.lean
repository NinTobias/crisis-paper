import Dynamics.Holes

/-!
# The invariant density when there is no hole
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace Transfer

variable {S : Sys} {r θ ρ : ℝ}

/-- The `L¹` distance on `[0,1]`. -/
def dist1 (φ ψ : ℝ → ℝ) : ℝ := mass fun x => |φ x - ψ x|

lemma mass_congr {φ ψ : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = ψ x) : mass φ = mass ψ :=
  integral_congr_Ioo zero_le_one h

lemma mass_mono {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, φ x ≤ ψ x) :
    mass φ ≤ mass ψ := integral_mono_Ioo zero_le_one hφ hψ h

lemma mass_add {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    mass (fun x => φ x + ψ x) = mass φ + mass ψ :=
  intervalIntegral.integral_add (hφ.ii _ _) (hψ.ii _ _)

lemma mass_sub {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    mass (fun x => φ x - ψ x) = mass φ - mass ψ :=
  intervalIntegral.integral_sub (hφ.ii _ _) (hψ.ii _ _)

lemma mass_smul (a : ℝ) (φ : ℝ → ℝ) : mass (fun x => a * φ x) = a * mass φ :=
  intervalIntegral.integral_const_mul _ _

lemma mass_const (a : ℝ) : mass (fun _ => a) = a := by simp [mass]

lemma dist1_nonneg {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) : 0 ≤ dist1 φ ψ :=
  mass_nonneg (hφ.sub hψ).abs fun _ _ => abs_nonneg _

lemma dist1_triangle {φ ψ χ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) (hχ : Nice χ) :
    dist1 φ χ ≤ dist1 φ ψ + dist1 ψ χ := by
  unfold dist1
  rw [← mass_add (hφ.sub hψ).abs (hψ.sub hχ).abs]
  exact mass_mono (hφ.sub hχ).abs ((hφ.sub hψ).abs.add (hψ.sub hχ).abs) fun x _ => abs_sub_le _ _ _

/-- Testing against a bounded function. -/
lemma mass_mul_sub_le {φ ψ χ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) (hχ : Nice χ) {M : ℝ}
    (hM : ∀ x, |χ x| ≤ M) : |mass (fun x => χ x * φ x) - mass (fun x => χ x * ψ x)| ≤ M * dist1 φ ψ := by
  rw [← mass_sub (hχ.mul hφ) (hχ.mul hψ)]
  unfold dist1
  rw [← mass_smul]
  have h1 : Nice fun x => χ x * φ x - χ x * ψ x := (hχ.mul hφ).sub (hχ.mul hψ)
  have h2 : ∀ x, |χ x * φ x - χ x * ψ x| ≤ M * |φ x - ψ x| := fun x => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := mass_mono (h1.smul (-1)) ((hφ.sub hψ).abs.smul M) fun x _ => by
      have := neg_abs_le (χ x * φ x - χ x * ψ x); have := h2 x; linarith
    rw [mass_smul] at this; linarith
  · exact mass_mono h1 ((hφ.sub hψ).abs.smul M) fun x _ => (le_abs_self _).trans (h2 x)

lemma P_add (φ ψ : ℝ → ℝ) : S.P (fun x => φ x + ψ x) = fun x => S.P φ x + S.P ψ x := by
  funext y; simp only [Sys.P]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma P_smul (a : ℝ) (φ : ℝ → ℝ) : S.P (fun x => a * φ x) = fun x => a * S.P φ x := by
  funext y; simp only [Sys.P]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma iter_add (φ ψ : ℝ → ℝ) : ∀ n, S.P^[n] (fun x => φ x + ψ x) =
    fun x => (S.P^[n] φ) x + (S.P^[n] ψ) x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_add φ ψ n, P_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma iter_smul (a : ℝ) (φ : ℝ → ℝ) : ∀ n, S.P^[n] (fun x => a * φ x) = fun x => a * (S.P^[n] φ) x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_smul a φ n, P_smul, Function.iterate_succ_apply']

lemma VB.indicator (a b : ℝ) (s : Set ℝ) : VB ((Icc a b).indicator fun _ => 1) s 2 := by
  refine ⟨fun x => if x < a then 0 else if x ≤ b then 1 else 2, fun x _ y _ hxy => ?_,
    fun x _ => by dsimp only; split_ifs <;> norm_num⟩
  simp only [Set.indicator_apply, mem_Icc]
  rcases lt_or_ge x a with h1 | h1 <;> rcases le_or_gt x b with h2 | h2 <;>
    rcases lt_or_ge y a with h3 | h3 <;> rcases le_or_gt y b with h4 | h4 <;>
    simp only [h1, h2, h3, h4, not_lt.mpr, not_le.mpr, if_true, if_false, and_true,
      and_false] <;> norm_num <;> linarith

namespace Good

variable (G : Good S r θ ρ)
include G

lemma mass_P_eq (hh : S.q 1 = S.p 2) {φ : ℝ → ℝ} (hN : Nice φ) : mass (S.P φ) = mass φ := by
  rw [G.mass_P hN, hh, intervalIntegral.integral_same, sub_zero]

lemma mass_iter (hh : S.q 1 = S.p 2) {φ : ℝ → ℝ} (hN : Nice φ) : ∀ n, mass (S.P^[n] φ) = mass φ
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', G.mass_P_eq hh (G.nice_iter hN n), mass_iter hh hN n]

lemma dist_P (hh : S.q 1 = S.p 2) {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    dist1 (S.P φ) (S.P ψ) ≤ dist1 φ ψ := by
  unfold dist1
  rw [← G.mass_P_eq hh (hφ.sub hψ).abs]
  refine mass_mono ((G.nice_P hφ).sub (G.nice_P hψ)).abs (G.nice_P (hφ.sub hψ).abs) fun x _ => ?_
  unfold Sys.P
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (G.g0 i _)]

lemma dist_iter (hh : S.q 1 = S.p 2) {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    ∀ n, dist1 (S.P^[n] φ) (S.P^[n] ψ) ≤ dist1 φ ψ
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (G.dist_P hh (G.nice_iter hφ n) (G.nice_iter hψ n)).trans (dist_iter hh hφ hψ n)

lemma var_decay (hh : S.q 1 = S.p 2) {φ : ℝ → ℝ} {V : ℝ} (hN : Nice φ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hV : VB φ (Ioo 0 1) V) :
    ∀ n, VB (S.P^[n] φ) (Ioo 0 1) (θ ^ n * V + 2 * θ / ρ / (1 - θ) * mass φ)
  | 0 => hV.mono (by
      have := G.θ0; have := G.ρ0; have h1 : 0 < 1 - θ := by linarith [G.θ1]
      have := mass_nonneg hN h
      have : 0 ≤ 2 * θ / ρ / (1 - θ) * mass φ := by positivity
      simp only [pow_zero, one_mul]; linarith)
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    refine (G.lasota_yorke (G.nice_iter hN n) (G.nonneg_iter h n) (var_decay hh hN h hV n)).mono ?_
    rw [G.mass_iter hh hN]
    have h1 : 1 - θ ≠ 0 := by linarith [G.θ1]
    have := G.ρ0.ne'
    refine le_of_eq ?_
    field_simp; ring

/-- **Doeblin contraction**: two functions of the cone with the same mass approach each other at a
geometric rate. -/
theorem contraction {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) (hh : S.q 1 = S.p 2) :
    ∃ (B : ℝ) (N : ℕ) (ε : ℝ), 0 < B ∧ 0 < N ∧ 0 < ε ∧ ε < 1 ∧
      2 * θ / ρ / (1 - θ) < B ∧ (∀ φ, Cone B φ → Cone B (S.P φ)) ∧
      ∀ k φ ψ, Cone B φ → Cone B ψ → mass φ = mass ψ →
        dist1 (S.P^[k * N] φ) (S.P^[k * N] ψ) ≤ 2 * mass φ * (1 - ε) ^ k := by
  have hθ0 := G.θ0; have hθ1 := G.θ1; have hρ := G.ρ0
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * θ / ρ / (1 - θ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨B, hBdef⟩ : ∃ B, B = 4 * C + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by linarith
  obtain ⟨n, κ, h₀, hκ, hh₀, hmin⟩ := minor G.r1 hη B (δ₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) hθ1
  have hCe : θ * C + 2 * θ / ρ = C := by rw [hC]; field_simp; ring
  have hstep : ∀ φ, Cone B φ → Cone B (S.P φ) := fun φ hφ =>
    ⟨G.nice_P hφ.nice, G.P_nonneg hφ.nonneg,
      (G.lasota_yorke hφ.nice hφ.nonneg hφ.var).mono (by
        rw [G.mass_P_eq hh hφ.nice]
        have h2 : θ * B + 2 * θ / ρ ≤ B := by nlinarith
        have := mul_le_mul_of_nonneg_right h2 hφ.mass0
        linarith)⟩
  have hiter : ∀ k φ, Cone B φ → Cone B (S.P^[k] φ) := by
    intro k φ hφ
    induction k with
    | zero => exact hφ
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  set Q : ℝ → ℝ := (Icc (1 / 4 : ℝ) (3 / 4)).indicator fun _ => 1 with hQ
  have hQn : Nice Q := (Nice.const 1).indicator measurableSet_Icc
  have hQm : mass Q = 1 / 2 := by
    have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioc 0 1 := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    unfold mass
    rw [intervalIntegral.integral_of_le zero_le_one, hQ, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr hsub, setIntegral_const,
      Measure.real, Real.volume_Icc]
    norm_num
  obtain ⟨κ', hκ'0, hκ'1, hκ'2, hκ'3⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ κ ∧ κ' ≤ 1 ∧ κ' * (4 + B) ≤ B := by
    refine ⟨min κ (min 1 (B / (4 + B))), lt_min hκ (lt_min one_pos (by positivity)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- splitting off a common part
  have split : ∀ φ, Cone B φ → ∃ φ', Cone B φ' ∧ mass φ' = (1 - κ' / 2) * mass φ ∧
      S.P^[n₁ + n] φ = fun x => φ' x + κ' * mass φ * Q x := by
    intro φ hφ
    have hm := hφ.mass0
    have hφN := hiter (n₁ + n) φ hφ
    refine ⟨fun x => (S.P^[n₁ + n] φ) x - κ' * mass φ * Q x, ⟨hφN.nice.sub (hQn.smul _), ?_, ?_⟩,
      ?_, by funext x; ring⟩
    · intro x hx
      by_cases hxQ : x ∈ Icc (1 / 4 : ℝ) (3 / 4)
      · have h1 := hmin S θ ρ G hP (by rw [hh, sub_self]; exact hh₀.le) _ (hiter n₁ φ hφ) x
          ⟨hxQ.1, by linarith [hxQ.2]⟩
        rw [G.mass_iter hh hφ.nice, ← Function.iterate_add_apply, add_comm n n₁] at h1
        have : Q x = 1 := by rw [hQ, indicator_of_mem hxQ]
        rw [this, mul_one]
        have : κ' * mass φ ≤ κ * mass φ := by gcongr
        linarith
      · have : Q x = 0 := by rw [hQ, indicator_of_notMem hxQ]
        rw [this, mul_zero, sub_zero]; exact hφN.nonneg x hx
    · have h1 := G.var_decay hh hφ.nice hφ.nonneg hφ.var (n₁ + n)
      have h2 := ((VB.indicator (1 / 4) (3 / 4) (Ioo 0 1)).smul (a := κ' * mass φ)
        (by positivity)).neg
      have h3 := h1.add h2
      simp only [← sub_eq_add_neg] at h3
      refine h3.mono ?_
      rw [mass_sub hφN.nice (hQn.smul _), mass_smul, hQm, G.mass_iter hh hφ.nice, ← hC]
      have h4 : θ ^ (n₁ + n) ≤ 1 / 4 := by
        rw [pow_add]
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ0 hθ1.le)).trans hn₁.le
      have h5 : θ ^ (n₁ + n) * (B * mass φ) ≤ 1 / 4 * (B * mass φ) := by gcongr
      have h6 : κ' * (4 + B) * mass φ ≤ B * mass φ := by gcongr
      have h7 : C * mass φ ≤ B / 4 * mass φ := by gcongr; linarith
      nlinarith
    · rw [mass_sub hφN.nice (hQn.smul _), mass_smul, hQm, G.mass_iter hh hφ.nice]; ring
  refine ⟨B, n₁ + n + 1, κ' / 2, hB, Nat.succ_pos _, by positivity, by linarith, by
    rw [← hC]; linarith, hstep, ?_⟩
  intro k
  induction k with
  | zero =>
    intro φ ψ hφ hψ he
    simp only [zero_mul, Function.iterate_zero, id, pow_zero, mul_one]
    unfold dist1
    have := mass_mono (hφ.nice.sub hψ.nice).abs (hφ.nice.add hψ.nice) fun x hx => by
      have h1 := hφ.nonneg x hx; have h2 := hψ.nonneg x hx
      rw [abs_le]; constructor <;> linarith
    rw [mass_add hφ.nice hψ.nice, ← he] at this; linarith
  | succ k ih =>
    intro φ ψ hφ hψ he
    obtain ⟨φ', c1, m1, e1⟩ := split φ hφ
    obtain ⟨ψ', c2, m2, e2⟩ := split ψ hψ
    have hsw : ∀ χ, S.P^[(k + 1) * (n₁ + n + 1)] χ =
        S.P (S.P^[k * (n₁ + n + 1)] (S.P^[n₁ + n] χ)) := by
      intro χ
      rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply' S.P,
        show (k + 1) * (n₁ + n + 1) = (k * (n₁ + n + 1) + (n₁ + n)).succ by
          rw [Nat.succ_eq_add_one]; ring]
    rw [hsw, hsw, e1, e2, iter_add, iter_add, ← he]
    have hQ' : Nice fun x => κ' * mass φ * Q x := hQn.smul _
    refine (G.dist_P hh ((G.nice_iter c1.nice _).add (G.nice_iter hQ' _))
      ((G.nice_iter c2.nice _).add (G.nice_iter hQ' _))).trans ?_
    have := ih φ' ψ' c1 c2 (by rw [m1, m2, he])
    unfold dist1 at this ⊢
    simp only [add_sub_add_right_eq_sub]
    refine this.trans (le_of_eq ?_)
    rw [m1]; ring

omit G in
lemma nice_liminf {u : ℕ → ℝ → ℝ} {M : ℝ} (hu : ∀ n, Measurable (u n)) (h0 : ∀ n x, 0 ≤ u n x)
    (hM : ∀ n x, u n x ≤ M) : Nice (fun x => liminf (fun n => u n x) atTop) ∧
    ∀ x, 0 ≤ liminf (fun n => u n x) atTop := by
  have b1 : ∀ x, IsBoundedUnder (· ≥ ·) atTop fun n => u n x := fun x =>
    isBoundedUnder_of ⟨0, fun n => h0 n x⟩
  have b2 : ∀ x, IsCoboundedUnder (· ≥ ·) atTop fun n => u n x := fun x =>
    (isBoundedUnder_of ⟨M, fun n => hM n x⟩ :
      IsBoundedUnder (· ≤ ·) atTop fun n => u n x).isCoboundedUnder_ge
  have h1 : ∀ x, 0 ≤ liminf (fun n => u n x) atTop := fun x =>
    le_liminf_of_le (b2 x) (Eventually.of_forall fun n => h0 n x)
  refine ⟨⟨Measurable.liminf hu, M, fun x => ?_⟩, h1⟩
  rw [abs_of_nonneg (h1 x)]
  exact liminf_le_of_frequently_le (Frequently.of_forall fun n => hM n x) (b1 x)

omit G in
/-- A sequence of bounded functions with summable `L¹` increments converges in `L¹`. -/
lemma L1_limit {u : ℕ → ℝ → ℝ} {M : ℝ} (hu : ∀ n, Nice (u n))
    (h0 : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u n x) (hM : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, u n x ≤ M)
    (hM0 : 0 ≤ M) (hs : Summable fun n => dist1 (u (n + 1)) (u n)) :
    ∃ h, Nice h ∧ (∀ x ∈ Ioo (0 : ℝ) 1, h x = liminf (fun n => u n x) atTop) ∧
      (∀ x, 0 ≤ h x) ∧ Tendsto (fun n => dist1 (u n) h) atTop (𝓝 0) := by
  set v : ℕ → ℝ → ℝ := fun n => (Ioo (0 : ℝ) 1).indicator (u n) with hv
  have hvn : ∀ n, Nice (v n) := fun n => (hu n).indicator measurableSet_Ioo
  have hv0 : ∀ n x, 0 ≤ v n x := fun n x => indicator_nonneg (h0 n) x
  have hvM : ∀ n x, v n x ≤ M := fun n x => by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [hv]; simp only [indicator_of_mem hx]; exact hM n x hx
    · rw [hv]; simp only [indicator_of_notMem hx]; exact hM0
  have hvu : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, v n x = u n x := fun n x hx => indicator_of_mem hx _
  obtain ⟨h1, h2⟩ := nice_liminf (fun n => (hvn n).1) hv0 hvM
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n => v n x) atTop (𝓝 (liminf (fun n => v n x) atTop)) := by
    have hint : ∀ n, Integrable (fun x => v (n + 1) x - v n x) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      fun n => (((hvn (n + 1)).sub (hvn n)).ii 0 1).1
    have hnorm : ∀ n, ∫ x in Ioc (0 : ℝ) 1, ‖v (n + 1) x - v n x‖ = dist1 (u (n + 1)) (u n) := by
      intro n
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_Ioo zero_le_one fun x hx => by
        rw [hvu _ x hx, hvu _ x hx, Real.norm_eq_abs]
    have hfin : ∫⁻ x in Ioc (0 : ℝ) 1, ∑' n, ‖v (n + 1) x - v n x‖ₑ ≠ ⊤ := by
      rw [lintegral_tsum fun n => (hint n).1.enorm]
      have : ∀ n, ∫⁻ x in Ioc (0 : ℝ) 1, ‖v (n + 1) x - v n x‖ₑ =
          ENNReal.ofReal (dist1 (u (n + 1)) (u n)) := fun n => by
        rw [← hnorm n, ofReal_integral_norm_eq_lintegral_enorm (hint n)]
      simp only [this]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => dist1_nonneg (hu _) (hu _)) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hint n).1.enorm) hfin]
      with x hx
    have h3 : Summable fun n => ‖v (n + 1) x - v n x‖ := by
      have := ENNReal.summable_toReal hx.ne
      simpa using this
    have h4 : CauchySeq fun n => v n x := by
      refine cauchySeq_of_summable_dist (h3.congr fun n => ?_)
      rw [dist_comm, Real.dist_eq, Real.norm_eq_abs]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h4
    rwa [hy.liminf_eq]
  refine ⟨_, h1, fun x hx => ?_, h2, ?_⟩
  · simp only [hvu _ x hx]
  have hlim : Tendsto (fun n => ∫ x in (0 : ℝ)..1, |v n x - liminf (fun n => v n x) atTop|) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M)
      (Eventually.of_forall fun n => ((hvn n).sub h1).abs.1.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_)
      intervalIntegrable_const ?_
    · obtain ⟨_, -⟩ := h1
      have k1 : liminf (fun n => v n x) atTop ≤ M :=
        liminf_le_of_frequently_le (Frequently.of_forall fun n => hvM n x)
          (isBoundedUnder_of ⟨0, fun n => hv0 n x⟩)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [hv0 n x, hvM n x, h2 x]
    · rw [uIoc_of_le zero_le_one]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with x hx hx'
      have := ((hx hx').sub_const (liminf (fun n => v n x) atTop)).abs
      simpa using this
  rw [intervalIntegral.integral_zero] at hlim
  refine hlim.congr fun n => ?_
  exact integral_congr_Ioo zero_le_one fun x hx => by rw [hvu n x hx]

/-- **The invariant density.** -/
theorem exists_density {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) (hh : S.q 1 = S.p 2) :
    ∃ h, Nice h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < h x) ∧ mass h = 1 ∧
      ∀ B φ, Cone B φ → Tendsto (fun k => dist1 (S.P^[k] φ) fun x => mass φ * h x) atTop (𝓝 0) := by
  obtain ⟨B, N, ε, hB, hN, hε, hε1, hCB, hstep, key⟩ := G.contraction hη hP hh
  have hθ0 := G.θ0; have hθ1 := G.θ1; have hρ := G.ρ0
  have hiter : ∀ k φ, Cone B φ → Cone B (S.P^[k] φ) := by
    intro k φ hφ
    induction k with
    | zero => exact hφ
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have one : Cone B fun _ => 1 := ⟨Nice.const 1, fun _ _ => zero_le_one, (VB.const 1 _).mono (by
    rw [mass_const]; linarith)⟩
  have hsup : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, (S.P^[k] fun _ => 1) x ≤ B + 1 := by
    intro k x hx
    have h1 := le_sup (hiter k _ one).nice (hiter k _ one).var x hx
    rwa [G.mass_iter hh one.nice, mass_const, mul_one] at h1
  have hgeo : Summable fun k : ℕ => 2 * (1 - ε) ^ k :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left 2
  have hinc : ∀ k, dist1 (S.P^[(k + 1) * N] fun _ => 1) (S.P^[k * N] fun _ => 1) ≤
      2 * (1 - ε) ^ k := by
    intro k
    have := key k _ _ (hiter N _ one) one (G.mass_iter hh one.nice N)
    rw [G.mass_iter hh one.nice, mass_const, mul_one, ← Function.iterate_add_apply] at this
    rwa [show (k + 1) * N = k * N + N by ring]
  obtain ⟨h, n1, n2, n3, n4⟩ := L1_limit (u := fun k => S.P^[k * N] fun _ => 1) (M := B + 1)
    (fun k => (hiter _ _ one).nice) (fun k => (hiter _ _ one).nonneg) (fun k => hsup _)
    (by linarith) (Summable.of_nonneg_of_le (fun k => dist1_nonneg (hiter _ _ one).nice
      (hiter _ _ one).nice) hinc hgeo)
  have hgeo0 : Tendsto (fun k : ℕ => (1 - ε) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hconv : ∀ φ, Cone B φ →
      Tendsto (fun k => dist1 (S.P^[k] φ) fun x => mass φ * h x) atTop (𝓝 0) := by
    intro φ hφ
    have hm := hφ.mass0
    have hnh : Nice fun x => mass φ * h x := n1.smul _
    have hc : Cone B fun _ => mass φ := ⟨Nice.const _, fun _ _ => hm, (VB.const _ _).mono (by
      rw [mass_const]; positivity)⟩
    have hbound : ∀ k, dist1 (S.P^[k] φ) (fun x => mass φ * h x) ≤
        2 * mass φ * (1 - ε) ^ (k / N) +
          mass φ * dist1 (S.P^[(k / N) * N] fun _ => 1) h := by
      intro k
      refine (dist1_triangle (hiter k _ hφ).nice
        (hiter (k / N * N) _ hc).nice hnh).trans (add_le_add ?_ ?_)
      · have := key (k / N) (S.P^[k % N] φ) (fun _ => mass φ) (hiter _ _ hφ) hc (by
          rw [G.mass_iter hh hφ.nice, mass_const])
        rw [G.mass_iter hh hφ.nice, ← Function.iterate_add_apply, Nat.div_add_mod'] at this
        exact this
      · have e1 : S.P^[k / N * N] (fun _ => mass φ) =
            fun x => mass φ * (S.P^[k / N * N] fun _ => 1) x := by
          rw [← iter_smul]; simp
        rw [e1]; unfold dist1
        rw [← mass_smul]
        refine le_of_eq (mass_congr fun x _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    have hdiv : Tendsto (fun k => k / N) atTop atTop := Nat.tendsto_div_const_atTop hN.ne'
    refine squeeze_zero (fun k => dist1_nonneg (hiter k _ hφ).nice hnh) hbound ?_
    have := ((hgeo0.comp hdiv).const_mul (2 * mass φ)).add ((n4.comp hdiv).const_mul (mass φ))
    simpa using this
  have hmass : mass h = 1 := by
    have h1 : ∀ k, |1 - mass h| ≤ dist1 (S.P^[k * N] fun _ => 1) h := by
      intro k
      have := mass_mul_sub_le (hiter (k * N) _ one).nice n1 (Nice.const 1) (M := 1)
        fun _ => by simp
      simp only [one_mul] at this
      rwa [G.mass_iter hh one.nice, mass_const] at this
    have h2 := ge_of_tendsto' n4 h1
    have := abs_nonpos_iff.mp h2; linarith
  refine ⟨h, n1, n3, fun x hx => ?_, hmass, fun B' φ hφ => ?_⟩
  · -- positivity
    obtain ⟨n₀, κ, h₀, hκ, hh₀, hmin⟩ := minor G.r1 hη B (δ₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) G.r1
    obtain ⟨l, hl, hl'⟩ := G.near_cyl (x := 1 / 2) ⟨by norm_num, by norm_num⟩ n
    have h1 := hl' x (Ioo_subset_Icc_self hx)
    rw [hh, sub_self, zero_add] at h1
    have h1' := abs_le.mp h1
    set δ := min (1 / 2) (min x (1 - x)) with hδdef
    have hδ : δ ∈ Ioc (0 : ℝ) (1 / 2) :=
      ⟨lt_min (by norm_num) (lt_min hx.1 (by linarith [hx.2])), min_le_left _ _⟩
    have d1 : δ ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have d2 : δ ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := low_le hη hP l δ hδ x ⟨d1, by linarith⟩
    have h3 := low_pos hη l.length δ hδ
    have h4 : ∀ k ≥ n₀ + l.length, low η l.length δ * κ ≤ (S.P^[k] fun _ => 1) x := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h5 := G.iter_ge (G.nonneg_iter one.nonneg (n₀ + j)) l x hx
      rw [← Function.iterate_add_apply, show l.length + (n₀ + j) = n₀ + l.length + j by ring] at h5
      refine le_trans ?_ h5
      have h6 := hmin S θ ρ G hP (by rw [hh, sub_self]; exact hh₀.le) _ (hiter j _ one)
        (sig S l x) ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
      rw [G.mass_iter hh one.nice, mass_const, mul_one, ← Function.iterate_add_apply] at h6
      exact mul_le_mul h2 h6 hκ.le (h3.le.trans h2)
    rw [n2 x hx]
    refine lt_of_lt_of_le (mul_pos h3 hκ) ?_
    refine le_liminf_of_le (isBoundedUnder_of ⟨B + 1, fun k => hsup _ x hx⟩ :
      IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop (n₀ + l.length)] with k hk
    exact h4 _ (hk.trans (Nat.le_mul_of_pos_right k hN))
  · -- every function of bounded variation enters the cone
    obtain ⟨n, hn⟩ : ∃ n : ℕ, θ ^ n * B' + 2 * θ / ρ / (1 - θ) ≤ B := by
      have h1 : Tendsto (fun n : ℕ => θ ^ n * B' + 2 * θ / ρ / (1 - θ)) atTop
          (𝓝 (0 * B' + 2 * θ / ρ / (1 - θ))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const B').add_const _
      rw [zero_mul, zero_add] at h1
      exact ((h1.eventually (gt_mem_nhds hCB)).exists).imp fun _ => le_of_lt
    have hφn : Cone B (S.P^[n] φ) := by
      refine ⟨G.nice_iter hφ.nice n, G.nonneg_iter hφ.nonneg n,
        (G.var_decay hh hφ.nice hφ.nonneg hφ.var n).mono ?_⟩
      rw [G.mass_iter hh hφ.nice]
      have := mul_le_mul_of_nonneg_right hn hφ.mass0
      linarith
    have := hconv _ hφn
    rw [G.mass_iter hh hφ.nice] at this
    simp only [← Function.iterate_add_apply] at this
    exact (tendsto_add_atTop_iff_nat n).mp this

/-- `P` is dual to composition with the forward map `F`. -/
lemma duality (hh : S.q 1 = S.p 2) {F : ℝ → ℝ} (hFm : Measurable F)
    (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y) {φ ψ : ℝ → ℝ} (hφ : Nice φ) (hψ : Nice ψ) :
    mass (fun x => ψ (F x) * φ x) = mass fun x => ψ x * S.P φ x := by
  rw [← G.mass_P_eq hh ((hψ.comp hFm).mul hφ)]
  refine mass_congr fun y hy => ?_
  simp only [Sys.P]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hF i y hy]; ring

/-- The density is invariant and the forward map is ergodic. -/
theorem invariant {h : ℝ → ℝ} (hh : S.q 1 = S.p 2) (hN : Nice h)
    (hlim : ∀ B φ, Cone B φ → Tendsto (fun k => dist1 (S.P^[k] φ) fun x => mass φ * h x) atTop (𝓝 0))
    {F : ℝ → ℝ} (hFm : Measurable F) (hF : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, F (S.σ i y) = y) :
    (∀ ψ, Nice ψ → mass (fun x => ψ (F x) * h x) = mass fun x => ψ x * h x) ∧
    ∀ E : Set ℝ, MeasurableSet E →
      (∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), (F x ∈ E ↔ x ∈ E)) →
      volume (E ∩ Ioo 0 1) = 0 ∨ volume (Eᶜ ∩ Ioo 0 1) = 0 := by
  have test : ∀ B φ ψ, Cone B φ → Nice ψ →
      Tendsto (fun k => mass fun x => ψ x * (S.P^[k] φ) x) atTop
        (𝓝 (mass φ * mass fun x => ψ x * h x)) := by
    intro B φ ψ hφ hψ
    obtain ⟨M, hM⟩ := hψ.2
    have h1 := (hlim B φ hφ).const_mul M
    rw [mul_zero] at h1
    rw [← mass_smul, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    have := mass_mul_sub_le (G.nice_iter hφ.nice k) (hN.smul (mass φ)) hψ hM
    rw [Real.norm_eq_abs]
    convert this using 5
    ring
  have one : Cone 0 fun _ => 1 := ⟨Nice.const 1, fun _ _ => zero_le_one, (VB.const 1 _).mono (by simp)⟩
  constructor
  · intro ψ hψ
    have h1 := test _ _ _ one (hψ.comp hFm)
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr (test _ _ _ one hψ)
    have h3 := tendsto_nhds_unique h1 (h2.congr fun k => by
      rw [Function.iterate_succ_apply', G.duality hh hFm hF (G.nice_iter one.nice k) hψ])
    rwa [mass_const, one_mul, one_mul] at h3
  · intro E hE hinv
    set ψ : ℝ → ℝ := E.indicator fun _ => 1 with hψdef
    have hψ : Nice ψ := (Nice.const 1).indicator hE
    set c := mass fun x => ψ x * h x with hc
    -- the integrals of `1_E` against the iterates are constant
    have hconst : ∀ φ, Nice φ → ∀ k, mass (fun x => ψ x * (S.P^[k] φ) x) = mass fun x => ψ x * φ x := by
      intro φ hφ k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← G.duality hh hFm hF (G.nice_iter hφ k) hψ, ← ih]
        unfold mass
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hinv] with x hx
        have : ψ (F x) = ψ x := by
          by_cases hxE : x ∈ E
          · rw [hψdef, indicator_of_mem hxE, indicator_of_mem (hx.mpr hxE)]
          · rw [hψdef, indicator_of_notMem hxE, indicator_of_notMem fun h => hxE (hx.mp h)]
        rw [this]
    have hint : ∀ a ∈ Ioc (0 : ℝ) 1, ∫ x in (0 : ℝ)..a, ψ x = a * c := by
      intro a ha
      set φ : ℝ → ℝ := (Icc 0 a).indicator fun _ => 1 with hφdef
      have hφn : Nice φ := (Nice.const 1).indicator measurableSet_Icc
      have cut : ∀ χ : ℝ → ℝ, Nice χ → mass (fun x => χ x * φ x) = ∫ x in (0 : ℝ)..a, χ x := by
        intro χ hχ
        unfold mass
        rw [← intervalIntegral.integral_add_adjacent_intervals ((hχ.mul hφn).ii 0 a)
          ((hχ.mul hφn).ii a 1), integral_congr_Ioo (φ := fun x => χ x * φ x) (ψ := χ) ha.1.le
          fun x hx => by
            simp only [hφdef, indicator_of_mem (Ioo_subset_Icc_self hx), mul_one],
          integral_congr_Ioo (φ := fun x => χ x * φ x) (ψ := fun _ => 0) ha.2
          fun x hx => by
            simp only [hφdef, indicator_of_notMem (fun h : x ∈ Icc 0 a => absurd h.2 (not_le.mpr hx.1)),
              mul_zero]]
        simp
      have hm : mass φ = a := by
        have := cut _ (Nice.const 1)
        simp only [one_mul] at this
        rw [this]; simp
      have hcone : Cone (2 / a) φ := ⟨hφn, fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x, by
        rw [hm, div_mul_cancel₀ _ ha.1.ne']; exact VB.indicator 0 a _⟩
      have h1 := test _ _ _ hcone hψ
      rw [hm] at h1
      have h2 := tendsto_nhds_unique h1
        (tendsto_const_nhds.congr fun k => (hconst φ hφn k).symm)
      rw [← cut ψ hψ, ← h2]
    have hc0 : 0 ≤ c := by
      have := hint 1 ⟨one_pos, le_rfl⟩
      rw [one_mul] at this
      rw [← this]
      exact mass_nonneg hψ fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x
    have hmeas : (volume.restrict (Ioc (0 : ℝ) 1)).restrict E =
        ENNReal.ofReal c • volume.restrict (Ioc (0 : ℝ) 1) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      refine Measure.ext_of_Iic _ _ fun a => ?_
      rw [Measure.restrict_apply measurableSet_Iic, Measure.smul_apply,
        Measure.restrict_apply (measurableSet_Iic.inter hE), Measure.restrict_apply measurableSet_Iic]
      rcases le_or_gt a 0 with h0 | h0
      · have e1 : Iic a ∩ Ioc (0 : ℝ) 1 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, -⟩; linarith
        have e2 : Iic a ∩ E ∩ Ioc (0 : ℝ) 1 = ∅ := by
          rw [inter_right_comm, e1, empty_inter]
        rw [e1, e2]; simp
      · set b := min a 1 with hb
        have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨lt_min h0 one_pos, min_le_right _ _⟩
        have e1 : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc 0 b := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, hb, le_min_iff]; tauto
        have e2 : Iic a ∩ E ∩ Ioc (0 : ℝ) 1 = Ioc 0 b ∩ E := by
          rw [inter_right_comm, e1]
        have h1 := hint b hb'
        rw [intervalIntegral.integral_of_le hb'.1.le, hψdef, setIntegral_indicator hE,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h1
        rw [e1, e2, Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul hc0,
          mul_comm c b, ← h1, ENNReal.ofReal_toReal]
        exact ((measure_mono inter_subset_left).trans_lt (by simp)).ne
    rcases hc0.eq_or_lt with h0 | h0
    · left
      have h1 := congrArg (fun μ : Measure ℝ => μ univ) hmeas
      simp only [← h0, ENNReal.ofReal_zero, zero_smul, Measure.coe_zero, Pi.zero_apply,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply hE] at h1
      exact measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) h1
    · right
      have h1 := congrArg (fun μ : Measure ℝ => μ Eᶜ) hmeas
      simp only [Measure.restrict_apply hE.compl, Measure.smul_apply, compl_inter_self,
        measure_empty, smul_eq_mul] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left (by
        rw [ENNReal.ofReal_eq_zero, not_le]; exact h0)
      exact measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) h2

end Good

end Transfer
