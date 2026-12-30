module

public import Dynamics.FineLeft
public import Dynamics.InverseBranch
public import CrisisEntropy

/-!
# The second iterate in the expanding coordinate
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- The inverse of the coordinate: `t = b/(1 - y²)`. -/
def xi (b y : ℝ) : ℝ := b / (1 - y ^ 2)

section coord
variable (hb : 0 < b)
include hb

lemma xi_pos {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : b ≤ xi b y := by
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  unfold xi; rw [le_div_iff₀ h1]; nlinarith [sq_nonneg y]

lemma lt_xi {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : b < xi b y := by
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  unfold xi; rw [lt_div_iff₀ h1]; nlinarith [pow_pos hy.1 2]

lemma eta_xi {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : eta b (xi b y) = y := by
  have h1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  unfold eta xi
  rw [show 1 - b / (b / (1 - y ^ 2)) = y ^ 2 by field_simp; ring, sqrt_sq hy.1]

lemma eta_sq (ht : b ≤ t) : eta b t ^ 2 = 1 - b / t := by
  refine sq_sqrt (sub_nonneg.mpr ?_)
  rw [div_le_one (hb.trans_le ht)]; exact ht

lemma eta_mem (ht : b ≤ t) : eta b t ∈ Ico (0 : ℝ) 1 := by
  refine ⟨sqrt_nonneg _, ?_⟩
  have h1 := eta_sq hb ht
  have h2 : 0 < b / t := div_pos hb (hb.trans_le ht)
  have h3 : 0 ≤ eta b t := sqrt_nonneg _
  nlinarith

lemma eta_memO (ht : b < t) : eta b t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨sqrt_pos.mpr ?_, (eta_mem hb ht.le).2⟩
  rw [sub_pos, div_lt_one (hb.trans ht)]; exact ht

lemma xi_eta (ht : b ≤ t) : xi b (eta b t) = t := by
  unfold xi; rw [eta_sq hb ht]
  rw [sub_sub_cancel, div_div_cancel₀ hb.ne']

lemma eta_lt (h1 : b ≤ a) (h2 : a < t) : eta b a < eta b t := by
  have ha := hb.trans_le h1
  have : b / t < b / a := div_lt_div_of_pos_left hb ha h2
  refine sqrt_lt_sqrt ?_ (by linarith)
  rw [sub_nonneg, div_le_one ha]; exact h1

lemma xi_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) : xi b x < xi b y := by
  unfold xi
  exact div_lt_div_of_pos_left hb (by nlinarith) (by nlinarith)

omit hb in
lemma hasDerivAt_xi {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (xi b) (2 * y * xi b y ^ 2 / b) y := by
  have h1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h := (hasDerivAt_const y b).div (((hasDerivAt_id y).pow 2).const_sub 1) h1
  refine HasDerivAt.congr_deriv h ?_
  simp only [xi, Pi.pow_apply, id]; push_cast; field_simp; ring

lemma hasDerivAt_eta (ht : b < t) : HasDerivAt (eta b) (b / (2 * t ^ 2 * eta b t)) t := by
  have h0 := hb.trans ht
  have h1 : 1 - b / t ≠ 0 := by
    have : b / t < 1 := by rw [div_lt_one h0]; exact ht
    linarith
  have h2 : HasDerivAt (fun t => 1 - b / t) (b / t ^ 2) t := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_const t b).div (hasDerivAt_id t) h0.ne').const_sub 1) ?_
    simp only [id]; field_simp; ring
  refine HasDerivAt.congr_deriv (h2.sqrt h1) ?_
  change b / t ^ 2 / (2 * eta b t) = _
  have := (eta_memO hb ht).1.ne'
  field_simp

/-- The forward map of a branch, seen in the coordinate `y`. -/
lemma hasDerivAt_fwd {τ : ℝ → ℝ} {τ' y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hd : HasDerivAt τ τ' (xi b y)) (hτ : b < τ (xi b y)) :
    HasDerivAt (fun y => eta b (τ (xi b y)))
      (τ' * (xi b y ^ 2 * eta b (xi b y)) / (τ (xi b y) ^ 2 * eta b (τ (xi b y)))) y := by
  have h := (hasDerivAt_eta hb hτ).comp y (hd.comp y (hasDerivAt_xi hy))
  refine HasDerivAt.congr_deriv h ?_
  rw [eta_xi hb ⟨hy.1.le, hy.2⟩]
  have := (eta_memO hb hτ).1.ne'
  have := (hb.trans hτ).ne'
  field_simp

end coord

lemma measurable_eta : Measurable (eta b) :=
  (measurable_const.sub (measurable_const.div measurable_id)).sqrt

lemma measurable_xi : Measurable (xi b) :=
  measurable_const.div (measurable_const.sub (measurable_id.pow_const 2))

/-- Data of one branch in the variable `t`. The interval is `ξ((p,q))`. -/
structure BrData (b p q : ℝ) (τ τ' gt : ℝ → ℝ) : Prop where
  hp : 0 ≤ p
  hpq : p < q
  hq : q ≤ 1
  d : ∀ y ∈ Ioo p q, HasDerivAt τ (τ' (xi b y)) (xi b y)
  lt : ∀ y ∈ Ioo p q, b < τ (xi b y)
  surj : ∀ x > b, ∃ y ∈ Ioo p q, τ (xi b y) = x
  g1 : ∀ y ∈ Ioo p q, gt (xi b y) * |τ' (xi b y)| * (xi b y ^ 2 * eta b (xi b y)) =
    τ (xi b y) ^ 2 * eta b (τ (xi b y))
  g2 : ∀ y ∈ Ioo p q, gt (xi b y) ≤ 0.917
  g3 : ∀ y ∈ Ioo p q, 0 < gt (xi b y)

namespace BrData

variable {p q : ℝ} {τ τ' gt : ℝ → ℝ}

lemma sub (B : BrData b p q τ τ' gt) : Ioo p q ⊆ Ioo 0 1 := Ioo_subset_Ioo B.hp B.hq

/-- The derivative in the coordinate `y`. -/
def s' (b : ℝ) (τ τ' : ℝ → ℝ) (y : ℝ) : ℝ :=
  τ' (xi b y) * (xi b y ^ 2 * eta b (xi b y)) / (τ (xi b y) ^ 2 * eta b (τ (xi b y)))

variable (B : BrData b p q τ τ' gt) (hb : 0 < b)
include B hb

lemma maps : MapsTo (fun y => eta b (τ (xi b y))) (Ioo p q) (Ioo 0 1) :=
  fun y hy => eta_memO hb (B.lt y hy)

lemma onto : SurjOn (fun y => eta b (τ (xi b y))) (Ioo p q) (Ioo 0 1) := fun z hz => by
  obtain ⟨y, hy, e⟩ := B.surj (xi b z) (lt_xi hb hz)
  exact ⟨y, hy, by simp only [e]; exact eta_xi hb ⟨hz.1.le, hz.2⟩⟩

lemma deriv : ∀ y ∈ Ioo p q, HasDerivAt (fun y => eta b (τ (xi b y))) (s' b τ τ' y) y :=
  fun y hy => hasDerivAt_fwd hb (B.sub hy) (B.d y hy) (B.lt y hy)

lemma g_mul : ∀ y ∈ Ioo p q, |s' b τ τ' y| * gt (xi b y) = 1 := by
  intro y hy
  have h1 := (eta_memO hb (B.lt y hy)).1
  have h2 := (eta_memO hb (lt_xi hb (B.sub hy))).1
  have h3 := hb.trans (B.lt y hy)
  have h4 := hb.trans (lt_xi hb (B.sub hy))
  unfold s'
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < xi b y ^ 2 * eta b (xi b y)),
    abs_of_pos (by positivity : 0 < τ (xi b y) ^ 2 * eta b (τ (xi b y))), div_mul_eq_mul_div,
    div_eq_one_iff_eq (by positivity), ← B.g1 y hy]
  ring

lemma low : ∀ y ∈ Ioo p q, 1 ≤ 0.917 * |s' b τ τ' y| := by
  intro y hy
  have h1 := B.g_mul hb y hy
  have h2 := B.g2 y hy
  calc 1 = |s' b τ τ' y| * gt (xi b y) := h1.symm
    _ ≤ |s' b τ τ' y| * 0.917 := by gcongr
    _ = _ := mul_comm _ _

lemma inv_mono (h : ∀ y ∈ Ioo p q, 0 ≤ τ' (xi b y)) :
    ∃ σ, Inv (fun y => eta b (τ (xi b y))) (s' b τ τ') p q 0.917 p q σ := by
  refine exists_inv_mono B.hpq (B.deriv hb) (fun y hy => ?_) (by norm_num) (B.maps hb) (B.onto hb)
  have h1 := B.low hb y hy
  rwa [abs_of_nonneg] at h1
  have h2 : 0 ≤ eta b (xi b y) := sqrt_nonneg _
  have h3 : 0 ≤ eta b (τ (xi b y)) := sqrt_nonneg _
  have := h y hy
  unfold s'; positivity

lemma inv_anti (h : ∀ y ∈ Ioo p q, τ' (xi b y) ≤ 0) :
    ∃ σ, Inv (fun y => eta b (τ (xi b y))) (s' b τ τ') p q 0.917 q p σ := by
  refine exists_inv_anti B.hpq (B.deriv hb) (fun y hy => ?_) (by norm_num) (B.maps hb) (B.onto hb)
  have h1 := B.low hb y hy
  rwa [abs_of_nonpos] at h1
  have h2 : 0 ≤ eta b (xi b y) := sqrt_nonneg _
  have h3 : 0 ≤ eta b (τ (xi b y)) := sqrt_nonneg _
  unfold s'
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (h y hy) (by positivity))
    (by positivity)

end BrData

/-! ### The three branches of `T` -/

lemma T_neg_gt (i : Idx w t₀ cs cm) (ht : 1 < t) : f i.c (f i.c (-t)) = -tau w i.c t := by
  have e1 : f i.c (-t) = uu i.c t := by unfold f uu; rw [abs_neg, abs_of_pos (by linarith)]
  have h1 := i.uu_pos ht
  rw [e1]
  unfold f tau
  rw [abs_of_pos h1, ← L_uu i.sub.W i.sub.hc ht]; unfold L; ring

lemma T_neg_lt (i : Idx w t₀ cs cm) : f i.c (f i.c (-t)) = -phi i.c (phi i.c t) := by
  rw [f_neg, f_neg]; rfl

/-- Surjectivity of the branches, from the entropy part. -/
lemma onto_lap (i : Idx w t₀ cs cm) (k : Fin 3) {x : ℝ} (hx : i.b ≤ x) :
    ∃ t : ℝ, ((-t : ℝ) : EReal) ∈ lap w i.b k ∧ t ≠ 1 ∧ i.b ≤ t ∧ f i.c (f i.c (-t)) = -x := by
  have S : Setup w i.c i.a i.b := ⟨i.sub.W, i.sub.hc, i.sub.H⟩
  have hmem : ((-x : ℝ) : EReal) ∈ XX i.b := ⟨bot_le, EReal.coe_le_coe_iff.mpr (by linarith)⟩
  obtain ⟨z, hz, e⟩ := S.T_onto i.sub.beta_le k hmem
  have hzX := S.lap_subset k hz
  induction z using EReal.rec with
  | bot => rw [S.T_bot] at e; exact absurd e.symm (EReal.coe_ne_bot _)
  | top => exact absurd hzX.2 (by simp)
  | coe z =>
    have hzb : z ≤ -i.b := EReal.coe_le_coe_iff.mp hzX.2
    have hb := i.b_pos
    have hz1 : -z ≠ 1 := by
      intro h
      have : z = -1 := by linarith
      rw [this, S.T_neg_one] at e; exact absurd e.symm (EReal.coe_ne_bot _)
    refine ⟨-z, by rwa [neg_neg], hz1, by linarith, ?_⟩
    rw [neg_neg]
    have hz0 : z ≠ 0 := by linarith
    have hfz : f i.c z ≠ 0 := by
      unfold f
      refine mul_ne_zero (mul_ne_zero i.sub.hc.ne' (exp_pos _).ne') ?_
      rw [abs_of_neg (by linarith)]
      exact log_ne_zero_of_pos_of_ne_one (by linarith) hz1
    rw [TT_apply, fhat_coe hz0, fhat_coe hfz] at e
    exact_mod_cast e

end Crisis
