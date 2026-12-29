import CrisisMore
import EntropyTools
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Theorem 7: topological entropy at the crisis

`fhat c : EReal → EReal` is the continuous extension of `f c` with `-∞ ↦ 0`, `0 ↦ -∞` and
`+∞ ↦ +∞`. The paper uses its restriction to `[-∞, 1]`. `EReal` is a compact Hausdorff space, so it
carries exactly one compatible uniform structure, and `coverEntropy` is the topological entropy.

* `continuous_fhat`
* `entropy_crisis`: at `c = c*` the entropy of `fhat c` on `K̄ = [-∞, -b] ∪ [-a, κ c]` is `log 3 / 2`
* `entropy_below`: for `0 < c < c*` the entropy of `fhat c` on `[-∞, 1]` is at least `log 3 / 2`
* `exists_periodic`: at least `3 ^ n - 1` real points with `f^(2n) x = x`
* `infinite_periodic`: infinitely many periodic points outside the basin of the fixed point
-/

open Set Filter Topology Dynamics

namespace Crisis

noncomputable section

/-- The unique uniform structure of the compact Hausdorff space `[-∞, +∞]`. -/
local instance : UniformSpace EReal := uniformSpaceOfCompactR1

variable {a b c t₀ w : ℝ}

/-- The continuous extension of `f c` to `[-∞, +∞]`. -/
def fhat (c : ℝ) (x : EReal) : EReal :=
  if x = ⊥ then 0 else if x = ⊤ then ⊤ else if x = 0 then ⊥ else ((f c x.toReal : ℝ) : EReal)

@[simp] lemma fhat_bot : fhat c ⊥ = 0 := by simp [fhat]
@[simp] lemma fhat_top : fhat c ⊤ = ⊤ := by simp [fhat]
@[simp] lemma fhat_zero : fhat c 0 = ⊥ := by simp [fhat]

lemma fhat_coe {x : ℝ} (hx : x ≠ 0) : fhat c x = ((f c x : ℝ) : EReal) := by
  simp [fhat, hx]

/-! ### Monotonicity of `f` -/

lemma f_mono_left (W : IsOmega w) (hc : 0 < c) : StrictMonoOn (f c) (Iic (-(1 / w))) := by
  have hw := W.pos
  have h1 : 0 < 1 / w := by positivity
  have hd : ∀ x ∈ Iic (-(1 / w)), x ≠ 0 := fun x hx => by
    have := mem_Iic.mp hx; intro h; linarith
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun x hx => (hasDerivAt_f_ne c (hd x hx)).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Iic] at hx
  have hx' : x < -(1 / w) := hx
  have hy : 1 / w < -x := by linarith
  rw [(hasDerivAt_f_ne c (hd x hx'.le)).deriv, abs_of_neg (by linarith)]
  have h2 : w < Real.log (-x) := by
    have := Real.log_lt_log h1 hy
    rwa [one_div, Real.log_inv, W.log_eq, neg_neg] at this
  have h3 : 1 / (-x) < w := by
    rw [div_lt_iff₀ (h1.trans hy)]; rw [div_lt_iff₀ hw] at hy; linarith
  have h4 : 1 / x = -(1 / (-x)) := by rw [one_div_neg_eq_neg_one_div, neg_neg]
  have := Real.exp_pos x
  rw [h4]; exact mul_pos (by positivity) (by linarith)

lemma f_anti_mid (W : IsOmega w) (hc : 0 < c) : StrictAntiOn (f c) (Ico (-(1 / w)) 0) := by
  have hw := W.pos
  have h1 : 0 < 1 / w := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun x hx => (hasDerivAt_f_ne c hx.2.ne).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ico] at hx
  have hy : -x < 1 / w := by linarith [hx.1]
  have hy0 : 0 < -x := by linarith [hx.2]
  rw [(hasDerivAt_f_ne c hx.2.ne).deriv, abs_of_neg hx.2]
  have h2 : Real.log (-x) < w := by
    have := Real.log_lt_log hy0 hy
    rwa [one_div, Real.log_inv, W.log_eq, neg_neg] at this
  have h3 : w < 1 / (-x) := by
    rw [lt_div_iff₀ hy0]; rw [lt_div_iff₀ hw] at hy; linarith
  have h4 : 1 / x = -(1 / (-x)) := by rw [one_div_neg_eq_neg_one_div, neg_neg]
  have := Real.exp_pos x
  rw [h4]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

lemma f_mono_right (hc : 0 < c) : StrictMonoOn (f c) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (hasDerivAt_f_ne c (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ioi] at hx
  have hx0 : 0 < x := hx
  rw [(hasDerivAt_f_ne c hx0.ne').deriv, abs_of_pos hx0]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  rw [one_div, Real.log_inv, ← one_div] at h2
  have := Real.exp_pos x
  exact mul_pos (by positivity) (by linarith)

/-! ### Continuity of `fhat` -/

theorem continuous_fhat (hc : 0 < c) : Continuous (fhat c) := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x with
  | bot =>
    rw [ContinuousAt, fhat_bot, tendsto_order]
    have nonneg : ∀ x : EReal, x < ((-1 : ℝ) : EReal) → 0 ≤ fhat c x := by
      intro x hx
      induction x with
      | bot => simp
      | top => exact absurd hx (not_lt.mpr le_top)
      | coe x =>
        have hx1 : x < -1 := EReal.coe_lt_coe_iff.mp hx
        rw [fhat_coe (by linarith)]
        obtain ⟨w, W, -⟩ := exists_omega
        exact_mod_cast (f_left W hc hx1).1.le
    constructor
    · intro u hu
      filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe (-1))] with x hx
      exact hu.trans_le (nonneg x hx)
    · intro u hu
      obtain ⟨ε, hε, hεu⟩ := EReal.lt_iff_exists_real_btwn.mp hu
      have hε0 : 0 < ε := by exact_mod_cast hε
      have h1 : Tendsto (fun y : ℝ => c * (y ^ 1 * Real.exp (-y))) atTop (𝓝 (c * 0)) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul c
      rw [mul_zero] at h1
      obtain ⟨R, hR⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds hε0))
      filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe (min (-R) (-1)))] with x hx
      induction x with
      | bot => simpa using hu
      | top => exact absurd (mem_Iio.mp hx) (not_lt.mpr le_top)
      | coe x =>
        have hx1 : x < min (-R) (-1) := EReal.coe_lt_coe_iff.mp hx
        have hx2 := hx1.trans_le (min_le_left _ _)
        have hx3 := hx1.trans_le (min_le_right _ _)
        rw [fhat_coe (by linarith)]
        refine lt_trans ?_ hεu
        have h2 := hR (-x) (by linarith)
        have h3 : f c x ≤ c * ((-x) ^ 1 * Real.exp (- -x)) := by
          unfold f
          rw [abs_of_neg (by linarith), neg_neg, pow_one]
          have h4 := Real.log_le_sub_one_of_pos (show 0 < -x by linarith)
          have := Real.exp_pos x
          calc c * Real.exp x * Real.log (-x) ≤ c * Real.exp x * (-x) := by
                gcongr; linarith
            _ = _ := by ring
        exact_mod_cast h3.trans_lt h2
  | top =>
    rw [ContinuousAt, fhat_top, EReal.tendsto_nhds_top_iff_real]
    intro M
    filter_upwards [Ioi_mem_nhds (EReal.coe_lt_top (max 1 (Real.exp (M / c))))] with x hx
    induction x with
    | bot => exact absurd (mem_Ioi.mp hx) (not_lt.mpr bot_le)
    | top => simp
    | coe x =>
      have hx1 : max 1 (Real.exp (M / c)) < x := EReal.coe_lt_coe_iff.mp hx
      have hx2 := (le_max_left _ _).trans_lt hx1
      have hx3 := (le_max_right _ _).trans_lt hx1
      have hx0 : 0 < x := by linarith
      rw [fhat_coe hx0.ne']
      have h1 : M / c < Real.log x := by
        rw [Real.lt_log_iff_exp_lt hx0]; exact hx3
      have h2 : 0 < Real.log x := Real.log_pos hx2
      have h3 : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
      have h4 : M < c * Real.log x := by rw [div_lt_iff₀ hc] at h1; linarith
      have h5 : c * Real.log x ≤ f c x := by
        unfold f; rw [abs_of_pos hx0]
        calc c * Real.log x = c * 1 * Real.log x := by ring
          _ ≤ c * Real.exp x * Real.log x := by gcongr
      exact_mod_cast h4.trans_le h5
  | coe x =>
    rw [ContinuousAt, EReal.nhds_coe, tendsto_map'_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [EReal.coe_zero, fhat_zero, EReal.tendsto_nhds_bot_iff_real]
      intro M
      have h1 : Tendsto (fun y : ℝ => c * Real.exp y) (𝓝[≠] 0) (𝓝 (c * Real.exp 0)) :=
        ((by fun_prop : Continuous fun y : ℝ => c * Real.exp y).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 := h1.pos_mul_atBot (by have := Real.exp_pos 0; positivity)
        Real.tendsto_log_nhdsNE_zero
      have h3 := h2.eventually (eventually_lt_atBot M)
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [h3] with y hy
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have := hy hy0
        simp only [Function.comp]
        rw [fhat_coe hy0]
        have e : f c y = c * Real.exp y * Real.log y := by unfold f; rw [Real.log_abs]
        rw [e]; exact_mod_cast this
    · rw [fhat_coe hx]
      have h1 : Tendsto (fun y : ℝ => ((f c y : ℝ) : EReal)) (𝓝 x) (𝓝 ((f c x : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (hasDerivAt_f_ne c hx).continuousAt
      refine h1.congr' ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp only [Function.comp]; rw [fhat_coe hy]

/-! ### Monotone branches of `fhat` -/

/-- Points of an interval `[u, v]` with real `v` are real or `-∞`. -/
lemma real_of_mem {x : EReal} {u v : ℝ} (hx : x ∈ Icc (u : EReal) v) :
    ∃ y : ℝ, x = y ∧ u ≤ y ∧ y ≤ v := by
  induction x with
  | bot => exact absurd hx.1 (not_le.mpr (EReal.bot_lt_coe u))
  | top => exact absurd hx.2 (not_le.mpr (EReal.coe_lt_top v))
  | coe y => exact ⟨y, rfl, EReal.coe_le_coe_iff.mp hx.1, EReal.coe_le_coe_iff.mp hx.2⟩

lemma one_lt_inv (W : IsOmega w) : 1 < 1 / w := by
  rw [lt_div_iff₀ W.pos]; linarith [W.lt_one]

lemma fhat_mono1 (W : IsOmega w) (hc : 0 < c) :
    StrictMonoOn (fhat c) (Icc ⊥ ((-(1 / w) : ℝ) : EReal)) := by
  have hw := one_lt_inv W
  intro x hx y hy hxy
  induction y with
  | bot => exact absurd hxy (not_lt.mpr bot_le)
  | top => exact absurd hy.2 (not_le.mpr (EReal.coe_lt_top _))
  | coe y =>
    have hy1 : y ≤ -(1 / w) := EReal.coe_le_coe_iff.mp hy.2
    rw [fhat_coe (by linarith : y ≠ 0)]
    induction x with
    | bot => rw [fhat_bot]; exact_mod_cast (f_left W hc (by linarith)).1
    | top => exact absurd hxy (not_lt.mpr le_top)
    | coe x =>
      have hx1 : x ≤ -(1 / w) := EReal.coe_le_coe_iff.mp hx.2
      rw [fhat_coe (by linarith : x ≠ 0)]
      exact_mod_cast f_mono_left W hc hx1 hy1 (EReal.coe_lt_coe_iff.mp hxy)

lemma fhat_anti2 (W : IsOmega w) (hc : 0 < c) :
    StrictAntiOn (fhat c) (Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal)) := by
  intro x hx y hy hxy
  obtain ⟨x, rfl, hx1, hx2⟩ := real_of_mem hx
  obtain ⟨y, rfl, hy1, hy2⟩ := real_of_mem hy
  have hxy' : x < y := EReal.coe_lt_coe_iff.mp hxy
  have hx0 : x < 0 := by linarith
  rw [fhat_coe hx0.ne]
  rcases hy2.lt_or_eq with h | h
  · rw [fhat_coe h.ne]
    exact_mod_cast f_anti_mid W hc ⟨hx1, hx0⟩ ⟨hy1, h⟩ hxy'
  · subst h; rw [EReal.coe_zero, fhat_zero]; exact EReal.bot_lt_coe _

lemma fhat_mono3 (hc : 0 < c) {v : ℝ} :
    StrictMonoOn (fhat c) (Icc ((0 : ℝ) : EReal) (v : EReal)) := by
  intro x hx y hy hxy
  obtain ⟨x, rfl, hx1, hx2⟩ := real_of_mem hx
  obtain ⟨y, rfl, hy1, hy2⟩ := real_of_mem hy
  have hxy' : x < y := EReal.coe_lt_coe_iff.mp hxy
  have hy0 : 0 < y := by linarith
  rw [fhat_coe hy0.ne']
  rcases hx1.lt_or_eq with h | h
  · rw [fhat_coe h.ne']
    exact_mod_cast f_mono_right hc h hy0 hxy'
  · subst h; rw [EReal.coe_zero, fhat_zero]; exact EReal.bot_lt_coe _

/-! ### The laps -/

/-- `X = [-∞, -b]`. -/
def XX (b : ℝ) : Set EReal := Icc ⊥ ((-b : ℝ) : EReal)

/-- `Y = [-a, κ c]`. -/
def YY (w c a : ℝ) : Set EReal := Icc ((-a : ℝ) : EReal) ((kap w * c : ℝ) : EReal)

/-- The laps `X₁ = [-∞, x*]`, `X₂ = [x*, -1]`, `X₃ = [-1, -b]` of `T = fhat ∘ fhat`. -/
def lap (w b : ℝ) : Fin 3 → Set EReal
  | 0 => Icc ⊥ ((-(1 / w) : ℝ) : EReal)
  | 1 => Icc ((-(1 / w) : ℝ) : EReal) ((-1 : ℝ) : EReal)
  | 2 => Icc ((-1 : ℝ) : EReal) ((-b : ℝ) : EReal)

/-- `T = fhat ∘ fhat`. -/
def TT (c : ℝ) : EReal → EReal := (fhat c)^[2]

lemma TT_apply (x : EReal) : TT c x = fhat c (fhat c x) := rfl

/-- The standing assumptions of Theorem 7. -/
structure Setup (w c a b : ℝ) : Prop where
  W : IsOmega w
  hc : 0 < c
  H : IsCycle c a b

namespace Setup

lemma b_pos (S : Setup w c a b) : 0 < b := S.H.a_pos.trans S.H.a_lt_b

lemma v_pos (S : Setup w c a b) : 0 < kap w * c := mul_pos (kap_pos S.W) S.hc

lemma val_crit (S : Setup w c a b) :
    fhat c ((-(1 / w) : ℝ) : EReal) = ((kap w * c : ℝ) : EReal) := by
  have := one_lt_inv S.W
  rw [fhat_coe (by linarith), f_crit S.W]

lemma val_neg_one (_ : Setup w c a b) : fhat c ((-1 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
  rw [fhat_coe (by norm_num)]; simp [f]

lemma val_b (S : Setup w c a b) : fhat c ((-b : ℝ) : EReal) = ((-a : ℝ) : EReal) := by
  rw [fhat_coe (by linarith [S.b_pos]), S.H.map_b]

lemma val_a (S : Setup w c a b) : fhat c ((-a : ℝ) : EReal) = ((-b : ℝ) : EReal) := by
  rw [fhat_coe (by linarith [S.H.a_pos]), S.H.map_a]

lemma val_v (S : Setup w c a b) :
    fhat c ((kap w * c : ℝ) : EReal) = ((-beta w c : ℝ) : EReal) := by
  rw [fhat_coe S.v_pos.ne', f_kap S.W S.hc]

lemma T_bot (_ : Setup w c a b) : TT c ⊥ = ⊥ := by rw [TT_apply, fhat_bot, fhat_zero]

lemma T_neg_one (S : Setup w c a b) : TT c ((-1 : ℝ) : EReal) = ⊥ := by
  rw [TT_apply, S.val_neg_one, EReal.coe_zero, fhat_zero]

lemma T_crit (S : Setup w c a b) :
    TT c ((-(1 / w) : ℝ) : EReal) = ((-beta w c : ℝ) : EReal) := by
  rw [TT_apply, S.val_crit, S.val_v]

lemma T_b (S : Setup w c a b) : TT c ((-b : ℝ) : EReal) = ((-b : ℝ) : EReal) := by
  rw [TT_apply, S.val_b, S.val_a]

lemma continuous_TT (S : Setup w c a b) : Continuous (TT c) :=
  (continuous_fhat S.hc).iterate 2

/-! Images of the pieces under `fhat`. -/

lemma maps1 (S : Setup w c a b) : MapsTo (fhat c) (lap w b 0)
    (Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)) := by
  intro x hx
  have m := (fhat_mono1 S.W S.hc).monotoneOn
  constructor
  · have := m (left_mem_Icc.mpr bot_le) hx hx.1; rwa [fhat_bot] at this
  · have := m hx (right_mem_Icc.mpr bot_le) hx.2; rwa [S.val_crit] at this

lemma maps2 (S : Setup w c a b) : MapsTo (fhat c) (lap w b 1)
    (Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)) := by
  have hw := one_lt_inv S.W
  intro x hx
  have m := (fhat_anti2 S.W S.hc).antitoneOn
  have h1 : ((-(1 / w) : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have h2 : ((-1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by norm_num)
  have hx' : x ∈ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) := ⟨hx.1, hx.2.trans h2⟩
  constructor
  · have := m hx' ⟨h1, h2⟩ hx.2; rwa [S.val_neg_one] at this
  · have := m ⟨le_rfl, h1.trans h2⟩ hx' hx.1; rwa [S.val_crit] at this

lemma maps3 (S : Setup w c a b) : MapsTo (fhat c) (lap w b 2)
    (Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal)) := by
  have hw := one_lt_inv S.W
  have hb := S.b_pos
  intro x hx
  have m := (fhat_anti2 S.W S.hc).antitoneOn
  have h1 : ((-(1 / w) : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have h2 : ((-b : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have h3 : ((-1 : ℝ) : EReal) ≤ ((-b : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.b_lt_one])
  have hx' : x ∈ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) := ⟨h1.trans hx.1, hx.2.trans h2⟩
  constructor
  · have := m hx' ⟨h1.trans h3, h2⟩ hx.2; rwa [S.val_b] at this
  · have := m ⟨h1, h3.trans h2⟩ hx' hx.1; rwa [S.val_neg_one] at this

lemma neg_a_mem (S : Setup w c a b) :
    Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal) ⊆ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) := by
  have hw := one_lt_inv S.W
  refine Icc_subset_Icc_left ?_
  exact EReal.coe_le_coe_iff.mpr (by linarith [S.H.a_lt_b, S.H.b_lt_one])

lemma maps4 (S : Setup w c a b) : MapsTo (fhat c) (Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal))
    (XX b) := by
  intro x hx
  refine ⟨bot_le, ?_⟩
  have h : ((-a : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.a_pos])
  have := (fhat_anti2 S.W S.hc).antitoneOn (S.neg_a_mem ⟨le_rfl, h⟩) (S.neg_a_mem hx) hx.1
  rwa [S.val_a] at this

lemma maps5 (S : Setup w c a b) : MapsTo (fhat c)
    (Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)) (Icc ⊥ ((-beta w c : ℝ) : EReal)) := by
  intro x hx
  refine ⟨bot_le, ?_⟩
  have h : ((0 : ℝ) : EReal) ≤ ((kap w * c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr S.v_pos.le
  have := (fhat_mono3 S.hc).monotoneOn hx (right_mem_Icc.mpr h) hx.2
  rwa [S.val_v] at this

/-! Surjectivity, by the intermediate value theorem. -/

lemma onto1 (S : Setup w c a b) :
    Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal) ⊆ fhat c '' (lap w b 0) := by
  have := intermediate_value_Icc (bot_le : (⊥ : EReal) ≤ ((-(1 / w) : ℝ) : EReal))
    (continuous_fhat S.hc).continuousOn
  rwa [fhat_bot, S.val_crit] at this

lemma onto2 (S : Setup w c a b) :
    Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal) ⊆ fhat c '' (lap w b 1) := by
  have hw := one_lt_inv S.W
  have h1 : ((-(1 / w) : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  have := intermediate_value_Icc' h1 (continuous_fhat S.hc).continuousOn
  rwa [S.val_neg_one, S.val_crit] at this

lemma onto3 (S : Setup w c a b) :
    Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal) ⊆ fhat c '' (lap w b 2) := by
  have h3 : ((-1 : ℝ) : EReal) ≤ ((-b : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.b_lt_one])
  have := intermediate_value_Icc' h3 (continuous_fhat S.hc).continuousOn
  rwa [S.val_neg_one, S.val_b] at this

lemma onto4 (S : Setup w c a b) :
    XX b ⊆ fhat c '' (Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal)) := by
  have h : ((-a : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.a_pos])
  have := intermediate_value_Icc' h (continuous_fhat S.hc).continuousOn
  rwa [S.val_a, EReal.coe_zero, fhat_zero] at this

lemma onto5 (S : Setup w c a b) (hβ : beta w c ≤ b) :
    XX b ⊆ fhat c '' (Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)) := by
  have h : ((0 : ℝ) : EReal) ≤ ((kap w * c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr S.v_pos.le
  have := intermediate_value_Icc h (continuous_fhat S.hc).continuousOn
  rw [S.val_v, EReal.coe_zero, fhat_zero] at this
  refine Subset.trans (Icc_subset_Icc_right ?_) this
  exact EReal.coe_le_coe_iff.mpr (by linarith)

lemma T_onto (S : Setup w c a b) (hβ : beta w c ≤ b) (i : Fin 3) : XX b ⊆ TT c '' (lap w b i) := by
  intro y hy
  fin_cases i
  · obtain ⟨z, hz, rfl⟩ := S.onto5 hβ hy
    obtain ⟨x, hx, rfl⟩ := S.onto1 hz
    exact ⟨x, hx, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := S.onto5 hβ hy
    obtain ⟨x, hx, rfl⟩ := S.onto2 hz
    exact ⟨x, hx, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := S.onto4 hy
    obtain ⟨x, hx, rfl⟩ := S.onto3 hz
    exact ⟨x, hx, rfl⟩

lemma lap_subset (S : Setup w c a b) (i : Fin 3) : lap w b i ⊆ XX b := by
  have hw := one_lt_inv S.W
  have hb := S.H.b_lt_one
  intro x hx
  refine ⟨bot_le, ?_⟩
  fin_cases i
  · exact hx.2.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  · exact hx.2.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  · exact hx.2

lemma cover_laps (_ : Setup w c a b) : XX b ⊆ ⋃ i, lap w b i := by
  intro x hx
  rcases le_total x ((-(1 / w) : ℝ) : EReal) with h | h
  · exact mem_iUnion.mpr ⟨0, bot_le, h⟩
  · rcases le_total x ((-1 : ℝ) : EReal) with h' | h'
    · exact mem_iUnion.mpr ⟨1, h, h'⟩
    · exact mem_iUnion.mpr ⟨2, h', hx.2⟩

/-- Two different laps meet only in `x*` or `-1`. -/
lemma lap_inter (S : Setup w c a b) {i j : Fin 3} (hij : i ≠ j) {x : EReal} (hi : x ∈ lap w b i)
    (hj : x ∈ lap w b j) : x = ((-(1 / w) : ℝ) : EReal) ∨ x = ((-1 : ℝ) : EReal) := by
  have hw := one_lt_inv S.W
  have h1 : ((-(1 / w) : ℝ) : EReal) < ((-1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · exact Or.inl (le_antisymm hi.2 hj.1)
  · exact absurd (hj.1.trans hi.2) (not_le.mpr h1)
  · exact Or.inl (le_antisymm hj.2 hi.1)
  · exact Or.inr (le_antisymm hi.2 hj.1)
  · exact absurd (hi.1.trans hj.2) (not_le.mpr h1)
  · exact Or.inr (le_antisymm hj.2 hi.1)

/-! ### Cylinders -/

/-- Points whose `T`-orbit follows the laps in the list `l` and then enters `B`. -/
def Cyl (w c b : ℝ) (B : Set EReal) : List (Fin 3) → Set EReal
  | [] => B
  | i :: l => lap w b i ∩ TT c ⁻¹' Cyl w c b B l

lemma Cyl_closed (S : Setup w c a b) {B : Set EReal} (hB : IsClosed B) :
    ∀ l, IsClosed (Cyl w c b B l)
  | [] => hB
  | i :: l => by
    refine IsClosed.inter ?_ ((S.Cyl_closed hB l).preimage S.continuous_TT)
    fin_cases i <;> exact isClosed_Icc

lemma Cyl_subset (S : Setup w c a b) {B : Set EReal} (hB : B ⊆ XX b) :
    ∀ l, Cyl w c b B l ⊆ XX b
  | [] => hB
  | i :: _ => inter_subset_left.trans (S.lap_subset i)

lemma Cyl_onto (S : Setup w c a b) (hβ : beta w c ≤ b) {B : Set EReal} (hB : B ⊆ XX b) :
    ∀ l, B ⊆ (TT c)^[l.length] '' Cyl w c b B l
  | [] => by simp [Cyl]
  | i :: l => by
    intro y hy
    obtain ⟨x', hx', rfl⟩ := S.Cyl_onto hβ hB l hy
    obtain ⟨x, hx, rfl⟩ := S.T_onto hβ i (S.Cyl_subset hB l hx')
    exact ⟨x, ⟨hx, hx'⟩, by rw [List.length_cons, Function.iterate_succ_apply]⟩

/-- If two different words of the same length share a point, its orbit meets `x*` or `-1`. -/
lemma Cyl_inter (S : Setup w c a b) {B : Set EReal} :
    ∀ l l' : List (Fin 3), l.length = l'.length → l ≠ l' → ∀ x, x ∈ Cyl w c b B l →
      x ∈ Cyl w c b B l' → ∃ i < l.length, (TT c)^[i] x = ((-(1 / w) : ℝ) : EReal) ∨
        (TT c)^[i] x = ((-1 : ℝ) : EReal)
  | [], [], _, h, _, _, _ => absurd rfl h
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | i :: l, j :: l', h, hne, x, hx, hx' => by
    by_cases hij : i = j
    · subst hij
      have hne' : l ≠ l' := fun e => hne (by rw [e])
      obtain ⟨k, hk, h1⟩ := S.Cyl_inter l l' (by simpa using h) hne' _ hx.2 hx'.2
      exact ⟨k + 1, by simpa using hk, by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, by simp, S.lap_inter hij hx.1 hx'.1⟩

lemma Cyl_orbit (S : Setup w c a b) {B : Set EReal} (hB : B ⊆ XX b) :
    ∀ l, ∀ x ∈ Cyl w c b B l, (∀ i < l.length, (TT c)^[i] x ∈ XX b) ∧ (TT c)^[l.length] x ∈ B
  | [] => fun x hx => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), hx⟩
  | j :: l => by
    intro x hx
    obtain ⟨h1, h2⟩ := S.Cyl_orbit hB l _ hx.2
    refine ⟨fun i hi => ?_, by rw [List.length_cons, Function.iterate_succ_apply]; exact h2⟩
    cases i with
    | zero => exact S.lap_subset j hx.1
    | succ i => rw [Function.iterate_succ_apply]; exact h1 i (by simpa using hi)

/-- After visiting `x*` or `-1` the orbit is stuck at `-b` or `-∞`, or has left `X`. -/
lemma stuck (S : Setup w c a b) (hβ : beta w c ≤ b) {x : EReal} {i n : ℕ} (hin : i < n)
    (h : (TT c)^[i] x = ((-(1 / w) : ℝ) : EReal) ∨ (TT c)^[i] x = ((-1 : ℝ) : EReal))
    (hX : (TT c)^[i + 1] x ∈ XX b) :
    (TT c)^[n] x = ⊥ ∨ (TT c)^[n] x = ((-b : ℝ) : EReal) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hin
  have e : (TT c)^[i + k + 1] x = (TT c)^[k] ((TT c)^[i + 1] x) := by
    rw [← Function.iterate_add_apply]; congr 1; ring
  rw [e]
  rw [Function.iterate_succ_apply'] at hX ⊢
  rcases h with h | h
  · rw [h, S.T_crit] at hX ⊢
    have h1 : -beta w c ≤ -b := EReal.coe_le_coe_iff.mp hX.2
    have h2 : beta w c = b := by linarith
    right; rw [h2]; exact Function.iterate_fixed S.T_b k
  · rw [h, S.T_neg_one]; left; exact Function.iterate_fixed S.T_bot k

/-! ### Lower bound for the entropy -/

theorem entropy_lower (S : Setup w c a b) (hβ : beta w c ≤ b) :
    ((Real.log 3 / 2 : ℝ) : EReal) ≤ coverEntropy (fhat c) (XX b) := by
  have hw := one_lt_inv S.W
  have key : ∀ k : ℕ, ((Real.log ((3 : ℝ) ^ k) / (2 * (k + 1) : ℕ) : ℝ) : EReal)
      ≤ coverEntropy (fhat c) (XX b) := by
    intro k
    have hsub := S.lap_subset 1
    have := entropy_ge_of_onto (g := fhat c) (F := XX b) (N := 2 * (k + 1))
      (P := fun v : Fin k → Fin 3 => Cyl w c b (lap w b 1) (List.ofFn v)) (by omega)
      (fun v => S.Cyl_closed isClosed_Icc _) ?_ (fun v => S.Cyl_subset hsub _) ?_
      ⟨⊥, bot_le, bot_le⟩
    · rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat] at this
    · intro v v' hv
      rw [Set.disjoint_left]
      intro x hx hx'
      have hl : (List.ofFn v).length = (List.ofFn v').length := by simp
      obtain ⟨i, hi, h⟩ := S.Cyl_inter _ _ hl (fun e => hv (List.ofFn_injective e)) x hx hx'
      obtain ⟨h1, h2⟩ := S.Cyl_orbit hsub _ x hx
      have hX : (TT c)^[i + 1] x ∈ XX b := by
        rcases (Nat.succ_le_of_lt hi).lt_or_eq with h' | h'
        · exact h1 _ h'
        · rw [show i + 1 = _ from h']; exact hsub h2
      rcases S.stuck hβ hi h hX with e | e
      · rw [e] at h2; exact absurd h2.1 (not_le.mpr (EReal.bot_lt_coe _))
      · rw [e] at h2
        have : -b ≤ -1 := EReal.coe_le_coe_iff.mp h2.2
        linarith [S.H.b_lt_one]
    · intro v y hy
      obtain ⟨z, hz, rfl⟩ := S.T_onto hβ 1 hy
      obtain ⟨x, hx, rfl⟩ := S.Cyl_onto hβ hsub (List.ofFn v) hz
      refine ⟨x, hx, ?_⟩
      rw [List.length_ofFn, Function.iterate_mul]
      exact Function.iterate_succ_apply' (TT c) k x
  have lim : Tendsto (fun k : ℕ => ((Real.log ((3 : ℝ) ^ k) / (2 * (k + 1) : ℕ) : ℝ) : EReal))
      atTop (𝓝 ((Real.log 3 / 2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) / (k + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 := h1.mul_const (Real.log 3 / 2)
    rw [one_mul] at h2
    refine h2.congr fun k => ?_
    rw [Real.log_pow]; push_cast; field_simp
  exact le_of_tendsto lim (Eventually.of_forall key)

/-! ### Upper bound for the entropy -/

lemma T_maps (S : Setup w c a b) (hβ : b ≤ beta w c) : MapsTo (TT c) (XX b) (XX b) := by
  have h5 : MapsTo (fhat c) (Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)) (XX b) := fun x hx =>
    ⟨bot_le, (S.maps5 hx).2.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (S.cover_laps hx)
  fin_cases i
  · exact h5 (S.maps1 hi)
  · exact h5 (S.maps2 hi)
  · exact S.maps4 (S.maps3 hi)

lemma inj_T (S : Setup w c a b) : InjPieces (TT c) (XX b) 3 := by
  have hw := one_lt_inv S.W
  have hb := S.b_pos
  have s1 : lap w b 1 ⊆ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
    Icc_subset_Icc_right (EReal.coe_le_coe_iff.mpr (by norm_num))
  have s2 : lap w b 2 ⊆ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
    Icc_subset_Icc (EReal.coe_le_coe_iff.mpr (by linarith)) (EReal.coe_le_coe_iff.mpr (by linarith))
  refine ⟨lap w b, S.cover_laps, fun i => ?_⟩
  fin_cases i
  · exact (fhat_mono3 S.hc).injOn.comp (fhat_mono1 S.W S.hc).injOn S.maps1
  · exact (fhat_mono3 S.hc).injOn.comp ((fhat_anti2 S.W S.hc).injOn.mono s1) S.maps2
  · exact ((fhat_anti2 S.W S.hc).injOn.mono S.neg_a_mem).comp
      ((fhat_anti2 S.W S.hc).injOn.mono s2) S.maps3

lemma inj_X (S : Setup w c a b) : InjPieces (fhat c) (XX b) 2 := by
  have hb := S.b_pos
  refine ⟨![Icc ⊥ ((-(1 / w) : ℝ) : EReal), Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal)], ?_, ?_⟩
  · intro x hx
    rcases le_total x ((-(1 / w) : ℝ) : EReal) with h | h
    · exact mem_iUnion.mpr ⟨0, bot_le, h⟩
    · exact mem_iUnion.mpr ⟨1, h, hx.2.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
  · intro i
    fin_cases i
    · exact (fhat_mono1 S.W S.hc).injOn
    · exact (fhat_anti2 S.W S.hc).injOn

lemma inj_Y (S : Setup w c a b) : InjPieces (fhat c) (YY w c a) 2 := by
  refine ⟨![Icc ((-a : ℝ) : EReal) ((0 : ℝ) : EReal),
    Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal)], ?_, ?_⟩
  · intro x hx
    rcases le_total x ((0 : ℝ) : EReal) with h | h
    · exact mem_iUnion.mpr ⟨0, hx.1, h⟩
    · exact mem_iUnion.mpr ⟨1, h, hx.2⟩
  · intro i
    fin_cases i
    · exact (fhat_anti2 S.W S.hc).injOn.mono S.neg_a_mem
    · exact (fhat_mono3 S.hc).injOn

lemma maps_XY (S : Setup w c a b) : MapsTo (fhat c) (XX b) (YY w c a) := by
  have h1 : ((-a : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.a_pos])
  have h2 : ((0 : ℝ) : EReal) ≤ ((kap w * c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr S.v_pos.le
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (S.cover_laps hx)
  fin_cases i
  · exact ⟨h1.trans (S.maps1 hi).1, (S.maps1 hi).2⟩
  · exact ⟨h1.trans (S.maps2 hi).1, (S.maps2 hi).2⟩
  · exact ⟨(S.maps3 hi).1, (S.maps3 hi).2.trans h2⟩

lemma maps_YX (S : Setup w c a b) (hβ : b ≤ beta w c) : MapsTo (fhat c) (YY w c a) (XX b) := by
  intro x hx
  rcases le_total x ((0 : ℝ) : EReal) with h | h
  · exact S.maps4 ⟨hx.1, h⟩
  · exact ⟨bot_le, (S.maps5 ⟨h, hx.2⟩).2.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩

lemma pieces_even (S : Setup w c a b) (hβ : b ≤ beta w c) (j : ℕ) :
    InjPieces (fhat c)^[2 * j] (XX b) (3 ^ j) := by
  rw [Function.iterate_mul]
  induction j with
  | zero => exact ⟨fun _ => univ, fun x _ => mem_iUnion.mpr ⟨⟨0, by norm_num⟩, trivial⟩,
      fun _ => Function.injective_id.injOn⟩
  | succ j ih =>
    have := S.inj_T.comp ih (S.T_maps hβ)
    rw [pow_succ']; exact this

lemma pieces_X (S : Setup w c a b) (hβ : b ≤ beta w c) (i : ℕ) :
    InjPieces (fhat c)^[i] (XX b) (2 * 3 ^ (i / 2)) := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have e : 2 * j / 2 = j := by omega
    rw [e]; exact (S.pieces_even hβ j).mono (by omega)
  · have e : (2 * j + 1) / 2 = j := by omega
    have m : MapsTo (fhat c)^[2 * j] (XX b) (XX b) := by
      rw [Function.iterate_mul]; exact (S.T_maps hβ).iterate j
    have := (S.pieces_even hβ j).comp S.inj_X m
    rw [e, Function.iterate_succ']; exact this.mono (by omega)

lemma pieces_Y (S : Setup w c a b) (hβ : b ≤ beta w c) (i : ℕ) :
    InjPieces (fhat c)^[i] (YY w c a) (4 * 3 ^ (i / 2)) := by
  cases i with
  | zero =>
    refine InjPieces.mono (M := 1) ⟨fun _ => univ, fun x _ => mem_iUnion.mpr ⟨⟨0, by norm_num⟩, trivial⟩,
      fun _ => Function.injective_id.injOn⟩ ?_
    norm_num
  | succ i =>
    have := S.inj_Y.comp (S.pieces_X hβ i) (S.maps_YX hβ)
    rw [Function.iterate_succ]
    refine this.mono ?_
    have : 3 ^ (i / 2) ≤ 3 ^ ((i + 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem entropy_upper (S : Setup w c a b) (hβ : b ≤ beta w c) :
    coverEntropy (fhat c) (XX b ∪ YY w c a) ≤ ((Real.log 3 / 2 : ℝ) : EReal) := by
  have hab : ((-b : ℝ) : EReal) < ((-a : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith [S.H.a_lt_b])
  have hav : ((-a : ℝ) : EReal) ≤ ((kap w * c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [S.H.a_pos, S.v_pos])
  have := entropy_le_of_pieces (g := fhat c) (F := XX b ∪ YY w c a) (C := 6) (ρ := 3)
    (fun x hx => hx.elim (fun h => Or.inr (S.maps_XY h)) (fun h => Or.inl (S.maps_YX hβ h)))
    (continuous_fhat S.hc).continuousOn {((-b : ℝ) : EReal), ((-a : ℝ) : EReal)} ?_ ?_
    (by norm_num) ?_
  · simpa using this
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Or.inl ⟨bot_le, le_rfl⟩
    · exact Or.inr ⟨le_rfl, hav⟩
  · intro x hx y hy hxy hd z hz
    have hb : ((-b : ℝ) : EReal) ∉ Icc x y := hd _ (by simp)
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact Or.inl ⟨bot_le, hz.2.trans hy.2⟩
      · exact absurd ⟨hx.2, hab.le.trans hy.1⟩ hb
    · rcases hy with hy | hy
      · exact absurd ((hx.1.trans hxy).trans hy.2) (not_le.mpr hab)
      · exact Or.inr ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  · intro i
    have := (S.pieces_X hβ i).union (S.pieces_Y hβ i)
    exact this.mono (by omega)

/-! ### Periodic points -/

lemma lap_ordConnected (i : Fin 3) : (lap w b i).OrdConnected := by
  fin_cases i <;> exact ordConnected_Icc

lemma T_mono_or_anti (S : Setup w c a b) (i : Fin 3) :
    MonotoneOn (TT c) (lap w b i) ∨ AntitoneOn (TT c) (lap w b i) := by
  have hw := one_lt_inv S.W
  have hb := S.b_pos
  have s1 : lap w b 1 ⊆ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
    Icc_subset_Icc_right (EReal.coe_le_coe_iff.mpr (by norm_num))
  have s2 : lap w b 2 ⊆ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
    Icc_subset_Icc (EReal.coe_le_coe_iff.mpr (by linarith)) (EReal.coe_le_coe_iff.mpr (by linarith))
  have m1 := (fhat_mono1 S.W S.hc).monotoneOn
  have m2 := (fhat_anti2 S.W S.hc).antitoneOn
  have m3 := (fhat_mono3 S.hc (v := kap w * c)).monotoneOn
  fin_cases i
  · exact Or.inl fun x hx y hy h => m3 (S.maps1 hx) (S.maps1 hy) (m1 hx hy h)
  · exact Or.inr fun x hx y hy h => m3 (S.maps2 hy) (S.maps2 hx) (m2 (s1 hx) (s1 hy) h)
  · exact Or.inl fun x hx y hy h =>
      m2 (S.neg_a_mem (S.maps3 hy)) (S.neg_a_mem (S.maps3 hx)) (m2 (s2 hx) (s2 hy) h)

lemma Cyl_ordConnected (S : Setup w c a b) : ∀ l, (Cyl w c b (XX b) l).OrdConnected
  | [] => ordConnected_Icc
  | i :: l => by
    have ih := S.Cyl_ordConnected l
    refine ⟨fun x hx z hz y hy => ?_⟩
    have hyl := (lap_ordConnected i).out hx.1 hz.1 hy
    refine ⟨hyl, ?_⟩
    rcases S.T_mono_or_anti i with m | m
    · exact ih.out hx.2 hz.2 ⟨m hx.1 hyl hy.1, m hyl hz.1 hy.2⟩
    · exact ih.out hz.2 hx.2 ⟨m hyl hz.1 hy.2, m hx.1 hyl hy.1⟩

lemma exists_fixed_in_Cyl (S : Setup w c a b) (hβ : beta w c ≤ b) (l : List (Fin 3)) :
    ∃ x ∈ Cyl w c b (XX b) l, (TT c)^[l.length] x = x := by
  have hon := S.Cyl_onto hβ (Subset.refl (XX b)) l
  obtain ⟨p, hp, ep⟩ := hon (show ⊥ ∈ XX b from ⟨bot_le, bot_le⟩)
  obtain ⟨q, hq, eq⟩ := hon (show ((-b : ℝ) : EReal) ∈ XX b from ⟨bot_le, le_rfl⟩)
  have hq2 := (S.Cyl_subset (Subset.refl _) l hq).2
  exact (S.Cyl_ordConnected l).isPreconnected.intermediate_value₂ hp hq
    (S.continuous_TT.iterate _).continuousOn continuousOn_id (by rw [ep]; exact bot_le)
    (by rw [eq]; exact hq2)

lemma fhat_coe_iterate {x : ℝ} : ∀ k, (∀ j ≤ k, (fhat c)^[j] (x : EReal) ≠ 0) →
    (fhat c)^[k] (x : EReal) = (((f c)^[k] x : ℝ) : EReal)
  | 0, _ => rfl
  | k + 1, h => by
    have ih := fhat_coe_iterate k fun j hj => h j (by omega)
    have h0 : (f c)^[k] x ≠ 0 := by
      have := h k (by omega); rw [ih] at this; exact_mod_cast this
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fhat_coe h0]

/-- **Theorem 7**, periodic points: at least `3 ^ n - 1` real solutions of `f^(2n) x = x` in
`(-∞, -b]` whose orbits avoid the singularity `0`. -/
theorem exists_periodic (S : Setup w c a b) (hβ : beta w c ≤ b) {n : ℕ} (hn : 0 < n) :
    ∃ A : Finset ℝ, 3 ^ n ≤ A.card + 1 ∧
      ∀ x ∈ A, x ≤ -b ∧ (f c)^[2 * n] x = x ∧ ∀ k, (f c)^[k] x ≠ 0 := by
  classical
  have hw := one_lt_inv S.W
  have hb := S.b_pos
  choose pt hpt hfix using fun v : Fin n → Fin 3 => S.exists_fixed_in_Cyl hβ (List.ofFn v)
  have hfix' : ∀ v, (TT c)^[n] (pt v) = pt v := fun v => by
    have := hfix v; rwa [List.length_ofFn] at this
  have hinj : Function.Injective pt := by
    intro v v' e
    by_contra hv
    have hl : (List.ofFn v).length = (List.ofFn v').length := by simp
    obtain ⟨i, hi, h⟩ := S.Cyl_inter _ _ hl (fun e => hv (List.ofFn_injective e)) (pt v)
      (hpt v) (by rw [e]; exact hpt v')
    obtain ⟨h1, h2⟩ := S.Cyl_orbit (Subset.refl _) _ _ (hpt v)
    have hX : (TT c)^[i + 1] (pt v) ∈ XX b := by
      rcases (Nat.succ_le_of_lt hi).lt_or_eq with h' | h'
      · exact h1 _ h'
      · rw [show i + 1 = _ from h']; exact h2
    rcases S.stuck hβ hi h hX with e' | e' <;> rw [hfix v] at e' <;> rw [e'] at h
    · rw [Function.iterate_fixed S.T_bot] at h
      rcases h with h | h <;> exact absurd h (EReal.bot_lt_coe _).ne
    · rw [Function.iterate_fixed S.T_b] at h
      rcases h with h | h
      · have := EReal.coe_eq_coe_iff.mp h; linarith [S.H.b_lt_one]
      · have := EReal.coe_eq_coe_iff.mp h; linarith [S.H.b_lt_one]
  let B : Finset EReal := (Finset.univ.image pt).erase ⊥
  have hB : ∀ y ∈ B, ∃ x : ℝ, y = x ∧ x ≤ -b := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h2
    have h3 := (S.Cyl_subset (Subset.refl _) _ (hpt v)).2
    generalize pt v = y at h1 h3
    induction y with
    | bot => exact absurd rfl h1
    | top => exact absurd h3 (not_le.mpr (EReal.coe_lt_top _))
    | coe x => exact ⟨x, rfl, EReal.coe_le_coe_iff.mp h3⟩
  refine ⟨B.image EReal.toReal, ?_, ?_⟩
  · have h1 : (B.image EReal.toReal).card = B.card := by
      refine Finset.card_image_of_injOn fun x hx y hy e => ?_
      obtain ⟨x, rfl, -⟩ := hB x hx
      obtain ⟨y, rfl, -⟩ := hB y hy
      simpa using e
    have h2 : (Finset.univ.image pt).card = 3 ^ n := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have h3 := Finset.pred_card_le_card_erase (s := Finset.univ.image pt) (a := ⊥)
    rw [h1, ← h2]; exact Nat.sub_le_iff_le_add.mp h3
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x, rfl, hxb⟩ := hB y hy
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    have hper : (fhat c)^[2 * n] (x : EReal) = x := by
      rw [Function.iterate_mul]; have := hfix' v; rwa [hv] at this
    have hx0 : x < 0 := by linarith
    have trap : ∀ m, ∀ z : EReal, (z = ⊥ ∨ z = 0) → ((fhat c)^[m] z = ⊥ ∨ (fhat c)^[m] z = 0) := by
      intro m
      induction m with
      | zero => exact fun z hz => hz
      | succ m ih =>
        intro z hz
        rw [Function.iterate_succ_apply]
        refine ih _ ?_
        rcases hz with rfl | rfl
        · right; simp
        · left; simp
    have avoid : ∀ k, (fhat c)^[k] (x : EReal) ≠ 0 := by
      intro k hk
      have h1 : (fhat c)^[2 * n * k] (x : EReal) = x := by
        rw [Function.iterate_mul]; exact Function.iterate_fixed hper k
      have h2 : k ≤ 2 * n * k := Nat.le_mul_of_pos_left k (by omega)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
      rw [hm, add_comm, Function.iterate_add_apply] at h1
      rcases trap m _ (Or.inr hk) with h | h <;> rw [h] at h1
      · exact absurd h1 (EReal.bot_lt_coe _).ne
      · have : (0 : ℝ) = x := by exact_mod_cast h1
        linarith
    rw [EReal.toReal_coe]
    refine ⟨hxb, ?_, fun k => ?_⟩
    · have := fhat_coe_iterate (c := c) (x := x) (2 * n) fun j _ => avoid j
      rw [hper] at this; exact_mod_cast this.symm
    · have h1 := fhat_coe_iterate (c := c) (x := x) k fun j _ => avoid j
      have := avoid k; rw [h1] at this; exact_mod_cast this

/-- **Theorem 7 (2)**: infinitely many periodic points that never reach the basin of `-s`. -/
theorem infinite_periodic (S : Setup w c a b) (hβ : beta w c ≤ b) {s : ℝ} (Fs : IsFixed c s) :
    {x : ℝ | (∃ n > 0, (f c)^[n] x = x) ∧ (∀ k, (f c)^[k] x ≠ 0) ∧
      ¬ Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))}.Infinite := by
  intro hfin
  obtain ⟨n, hn⟩ : ∃ n, hfin.toFinset.card + 1 < 3 ^ (n + 1) := by
    refine ⟨hfin.toFinset.card, ?_⟩
    have := Nat.lt_pow_self (n := hfin.toFinset.card + 1) (a := 3) (by norm_num)
    exact this
  obtain ⟨A, hA, hA'⟩ := S.exists_periodic hβ (Nat.succ_pos n)
  have hsub : A ⊆ hfin.toFinset := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hA' x hx
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨2 * n.succ, by omega, h2⟩, h3, fun hT => ?_⟩
    have h4 : Tendsto (fun m : ℕ => (f c)^[2 * n.succ * m] x) atTop (𝓝 (-s)) :=
      hT.comp (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by omega)) tendsto_id)
    have h5 : ∀ m : ℕ, (f c)^[2 * n.succ * m] x = x := fun m => by
      rw [Function.iterate_mul]; exact Function.iterate_fixed h2 m
    simp only [h5] at h4
    have h6 : x = -s := tendsto_nhds_unique tendsto_const_nhds h4
    linarith [(Fs.between S.hc S.H).2]
  have := Finset.card_le_card hsub
  rw [Nat.succ_eq_add_one] at hA
  omega

end Setup

/-- **Theorem 7 (1)**: at the crisis the topological entropy of `fhat c` on
`K̄ = [-∞, -b] ∪ [-a, κ c]` equals `log 3 / 2`. -/
theorem entropy_crisis (W : IsOmega w) (ht : IsT0 t₀) (hc : 0 < c) (C : IsCrisis w c)
    (H : IsCycle c a b) :
    coverEntropy (fhat c) (XX b ∪ YY w c a) = ((Real.log 3 / 2 : ℝ) : EReal) := by
  have S : Setup w c a b := ⟨W, hc, H⟩
  have e := C.cycle_eq W ht hc H
  exact le_antisymm (S.entropy_upper e.ge)
    ((S.entropy_lower e.le).trans (coverEntropy_monotone _ subset_union_left))

/-- **Theorem 7 (2)**: below the crisis the entropy of `fhat c` on `[-∞, 1]` is at least
`log 3 / 2`. -/
theorem entropy_below (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : cs < c1 t₀)
    (C : IsCrisis w cs) (hc : 0 < c) (hlt : c < cs) :
    ((Real.log 3 / 2 : ℝ) : EReal) ≤ coverEntropy (fhat c) (Icc ⊥ ((1 : ℝ) : EReal)) := by
  obtain ⟨a, b, H⟩ := exists_cycle ht hc (hlt.trans hcs)
  have S : Setup w c a b := ⟨W, hc, H⟩
  refine (S.entropy_lower (beta_lt_b W ht hcs C hc hlt H).le).trans (coverEntropy_monotone _ ?_)
  exact Icc_subset_Icc_right (EReal.coe_le_coe_iff.mpr (by linarith [S.b_pos]))

/-- Between the crisis and `c₁` the entropy on `K̄` is at most `log 3 / 2`. -/
theorem entropy_above (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) :
    coverEntropy (fhat c) (XX b ∪ YY w c a) ≤ ((Real.log 3 / 2 : ℝ) : EReal) :=
  (⟨W, hcs.trans_le hle, H⟩ : Setup w c a b).entropy_upper (b_le_beta W ht hcs C hle hc1 H)

end

end Crisis
