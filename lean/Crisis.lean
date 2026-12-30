module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The boundary crisis of `c eˣ ln|x|`

Formal proofs for the note `paper/crisis.tex`. Correspondence with the paper:

* Theorem 1: `existsUnique_fixed`, `IsFixed.hasDerivAt`, `IsFixed.attracting_iff`
* Lemma 2: `R_strictMonoOn`; Lemma 3: `multiplier_gt_one`
* Theorem 4: `exists_cycle`, `IsCycle.unique`, `IsCycle.repelling`, `no_cycle`, and `IsB.hasDerivAt`,
  `IsB.continuousOn_deriv`, `IsB.hasDerivAt_a`, `tendsto_b_zero`, `tendsto_b_c1` for `a(c)` and `b(c)`
* Corollary 5: `tendsto_fixed_all`
* Theorem 6: `existsUnique_crisis`, `beta_strictMono`, `beta_lt_one`, `K_not_tendsto`, `a_lt_beta`,
  `crit_tendsto`; the parts about the extension `fhat` are in `CrisisAbove.lean`

Theorem 7 is in `CrisisEntropy.lean`, the digits of Section 8 are in `CrisisDigits.lean`, Section 6 is
in the directory `Dynamics`, and the main theorem of the introduction is in `MainTheorem.lean`.

Convention: in Mathlib `Real.log 0 = 0`, so `f c 0 = 0`. Orbits that hit the singularity `0`
therefore stay at `0`; the paper leaves them out.
-/

@[expose] public section

open Real Set Filter Topology

namespace Crisis

noncomputable section

/-- The family `f_c(x) = c eˣ ln|x|`. (In Mathlib `Real.log 0 = 0`.) -/
def f (c x : ℝ) : ℝ := c * exp x * log |x|

/-- `L t = ln (1/t)`. -/
def L (t : ℝ) : ℝ := -log t

def A (t : ℝ) : ℝ := t + 1 / L t

/-- `f_c(-t) = -(c * r t)`. -/
def r (t : ℝ) : ℝ := exp (-t) * L t

def h (t : ℝ) : ℝ := t * r t

/-- `E t = t * A' t`. -/
def E (t : ℝ) : ℝ := t + 1 / L t ^ 2

variable {a b c t t₀ : ℝ}

lemma f_neg (c t : ℝ) : f c (-t) = -(c * r t) := by
  simp only [f, r, L, abs_neg, log_abs]; ring

lemma L_pos (h0 : 0 < t) (h1 : t < 1) : 0 < L t := by
  unfold L; linarith [log_neg h0 h1]

lemma r_pos (h0 : 0 < t) (h1 : t < 1) : 0 < r t := mul_pos (exp_pos _) (L_pos h0 h1)

lemma h_pos (h0 : 0 < t) (h1 : t < 1) : 0 < h t := mul_pos h0 (r_pos h0 h1)

lemma A_pos (h0 : 0 < t) (h1 : t < 1) : 0 < A t := by
  have := L_pos h0 h1; unfold A; positivity

lemma E_pos (h0 : 0 < t) (h1 : t < 1) : 0 < E t := by
  have := L_pos h0 h1; unfold E; positivity

lemma hasDerivAt_L (h0 : 0 < t) : HasDerivAt L (-(1 / t)) t := by
  have := (hasDerivAt_log h0.ne').neg
  rw [one_div]; exact this

lemma hasDerivAt_A (h0 : 0 < t) (h1 : t < 1) : HasDerivAt A (E t / t) t := by
  have hL := L_pos h0 h1
  have := (hasDerivAt_id t).add ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_L h0) hL.ne')
  refine HasDerivAt.congr_deriv this ?_
  unfold E; field_simp; ring

lemma hasDerivAt_E (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt E (1 + 2 / (t * L t ^ 3)) t := by
  have hL := L_pos h0 h1
  have := (hasDerivAt_id t).add
    ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_L h0).pow 2) (pow_pos hL 2).ne')
  refine HasDerivAt.congr_deriv this ?_
  simp only [Pi.pow_apply]
  field_simp; ring

lemma hasDerivAt_r (h0 : 0 < t) (h1 : t < 1) : HasDerivAt r (-(r t * A t / t)) t := by
  have hL := L_pos h0 h1
  have := ((hasDerivAt_neg t).exp).mul (hasDerivAt_L h0)
  refine HasDerivAt.congr_deriv this ?_
  unfold r A; field_simp; ring

lemma hasDerivAt_h (h0 : 0 < t) (h1 : t < 1) : HasDerivAt h (r t * (1 - A t)) t := by
  have := (hasDerivAt_id t).mul (hasDerivAt_r h0 h1)
  refine HasDerivAt.congr_deriv this ?_
  simp only [id]; field_simp; ring

/-- `t * L t ^ 2 ≤ 4 e⁻² < 0.5414`. -/
lemma exp_neg_two_lt : exp (-2 : ℝ) < 0.13535 := by
  have e1 := exp_one_gt_d9
  have : exp (-2 : ℝ) = 1 / (exp 1 * exp 1) := by
    rw [← exp_add, exp_neg, one_div]; norm_num
  rw [this, div_lt_iff₀ (by positivity)]
  nlinarith

lemma t_mul_L_sq (h0 : 0 < t) (h1 : t < 1) : t * L t ^ 2 < 0.5414 := by
  have hL := L_pos h0 h1
  have h2 : L t / 2 ≤ exp (L t / 2 - 1) := by linarith [add_one_le_exp (L t / 2 - 1)]
  have h3 : (L t / 2) ^ 2 ≤ exp (L t / 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : exp (L t / 2 - 1) ^ 2 = exp (L t) * exp (-2) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  have h5 : exp (L t) = 1 / t := by
    unfold L; rw [exp_neg, exp_log h0, one_div]
  have h6 := exp_neg_two_lt
  rw [h4, h5] at h3
  have h7 : t * (L t / 2) ^ 2 ≤ exp (-2) := by
    calc t * (L t / 2) ^ 2 ≤ t * (1 / t * exp (-2)) := by gcongr
      _ = exp (-2) := by field_simp
  nlinarith

/-- The inequality behind the monotonicity of `E ^ 2 / A ^ 3`. -/
lemma key_ineq {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (htz : t ≤ 0.5414 * z ^ 2) :
    3 * (t + z ^ 2) ^ 2 < 2 * (t + 2 * z ^ 3) * (t + z) := by
  have hz4 : 0 < z ^ 4 := by positivity
  have h1 : t ^ 2 ≤ 0.2932 * z ^ 4 := by
    have : t ^ 2 ≤ (0.5414 * z ^ 2) ^ 2 := pow_le_pow_left₀ ht.le htz 2
    nlinarith
  have h2 : -(0.2708 * z ^ 4) ≤ 2 * (t * z * ((1 - z) * (1 - 2 * z))) := by
    by_cases hc : 0 ≤ (1 - z) * (1 - 2 * z)
    · have : 0 ≤ t * z * ((1 - z) * (1 - 2 * z)) := by positivity
      linarith
    · have hc' : (1 - z) * (1 - 2 * z) < 0 := not_le.mp hc
      have hz2 : 1 / 2 ≤ z := by nlinarith
      have hq : -(1 / 8) ≤ (1 - z) * (1 - 2 * z) := by nlinarith [sq_nonneg (z - 3 / 4)]
      have hz3 : z ^ 3 ≤ 2 * z ^ 4 := by
        have : 0 < z ^ 3 := by positivity
        nlinarith
      have htz3 : t * z ≤ 0.5414 * z ^ 3 := by nlinarith
      have : -(t * z * (1 / 8)) ≤ t * z * ((1 - z) * (1 - 2 * z)) := by
        have : 0 < t * z := by positivity
        nlinarith
      linarith
  nlinarith

/-- `R = E² / A³`; its strict monotonicity is Lemma 2 of the paper. -/
def R (t : ℝ) : ℝ := E t ^ 2 / A t ^ 3

lemma continuousOn_of_hasDerivAt {g g' : ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ x ∈ s, HasDerivAt g (g' x) x) : ContinuousOn g s :=
  fun x hx => (hg x hx).continuousAt.continuousWithinAt

theorem R_strictMonoOn : StrictMonoOn R (Ioo 0 1) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt R
      ((2 * E x * (1 + 2 / (x * L x ^ 3)) * A x ^ 3 - E x ^ 2 * (3 * A x ^ 2 * (E x / x)))
        / (A x ^ 3) ^ 2) x := by
    rintro x ⟨h0, h1⟩
    have := ((hasDerivAt_E h0 h1).pow 2).div ((hasDerivAt_A h0 h1).pow 3)
      (pow_pos (A_pos h0 h1) 3).ne'
    refine HasDerivAt.congr_deriv this ?_
    simp only [Pi.pow_apply]; push_cast; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_of_hasDerivAt hd) ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  obtain ⟨h0, h1⟩ := hx
  have hL := L_pos h0 h1
  have hA := A_pos h0 h1
  have hE := E_pos h0 h1
  have key := key_ineq h0 (z := 1 / L x) (by positivity) (by
    have := t_mul_L_sq h0 h1
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]; exact this.le)
  have e1 : x + (1 / L x) ^ 2 = E x := by unfold E; rw [div_pow, one_pow]
  have e2 : x + 1 / L x = A x := rfl
  have e3 : x + 2 * (1 / L x) ^ 3 = x * (1 + 2 / (x * L x ^ 3)) := by field_simp
  rw [e1, e2, e3] at key
  refine div_pos ?_ (by positivity)
  have : 2 * E x * (1 + 2 / (x * L x ^ 3)) * A x ^ 3 - E x ^ 2 * (3 * A x ^ 2 * (E x / x))
      = E x * A x ^ 2 / x * (2 * (x * (1 + 2 / (x * L x ^ 3))) * A x - 3 * E x ^ 2) := by
    field_simp
  rw [this]
  exact mul_pos (by positivity) (by linarith)

/-- Comparison function. -/
def Psi (e t : ℝ) : ℝ :=
  log t + log (L t) - t + 2 / e * (√(A t) + 1 / √(A t))

lemma hasDerivAt_Psi {e : ℝ} (he : 0 < e) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (Psi e) ((1 - A t) / t * (1 - E t / (e * (A t * √(A t))))) t := by
  have hL := L_pos h0 h1
  have hA := A_pos h0 h1
  have hs : 0 < √(A t) := sqrt_pos.mpr hA
  have dA := (hasDerivAt_A h0 h1).sqrt hA.ne'
  have := (((hasDerivAt_log h0.ne').add ((hasDerivAt_L h0).log hL.ne')).sub (hasDerivAt_id t)).add
    ((dA.add ((hasDerivAt_const t (1 : ℝ)).div dA hs.ne')).const_mul (2 / e))
  refine HasDerivAt.congr_deriv this ?_
  have e0 : t⁻¹ + -(1 / t) / L t - 1 = (1 - A t) / t := by
    unfold A; field_simp; ring
  rw [e0]
  set s := √(A t) with hsdef
  have hA2 : A t = s ^ 2 := (sq_sqrt hA.le).symm
  rw [hA2]
  field_simp
  ring

/-- **Lemma 3.** -/
theorem multiplier_gt_one (ha : 0 < a) (hat : a < t₀) (htb : t₀ < b) (hb : b < 1)
    (hA0 : A t₀ = 1) (hab : h a = h b) : 1 < A a * A b := by
  have ht0 : 0 < t₀ := ha.trans hat
  have ht1 : t₀ < 1 := htb.trans hb
  have hE0 := E_pos ht0 ht1
  have hR0 : R t₀ = E t₀ ^ 2 := by unfold R; rw [hA0]; simp
  have Amono : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (E x / x) x := fun x hx => hasDerivAt_A hx.1 hx.2
  have hAm : StrictMonoOn A (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_of_hasDerivAt Amono) ?_
    intro x hx; rw [interior_Ioo] at hx
    rw [(Amono x hx).deriv]; exact div_pos (E_pos hx.1 hx.2) hx.1
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (Psi (E t₀))
      ((1 - A x) / x * (1 - E x / (E t₀ * (A x * √(A x))))) x :=
    fun x hx => hasDerivAt_Psi hE0 hx.1 hx.2
  have hsq : ∀ x ∈ Ioo (0 : ℝ) 1, (E t₀ * (A x * √(A x))) ^ 2 = E t₀ ^ 2 * A x ^ 3 := by
    intro x hx
    rw [mul_pow, mul_pow, sq_sqrt (A_pos hx.1 hx.2).le]; ring
  -- left of `t₀`
  have h1 : Psi (E t₀) a < Psi (E t₀) t₀ := by
    have : StrictMonoOn (Psi (E t₀)) (Ioc 0 t₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 t₀) (fun x hx =>
        (hd x ⟨hx.1, hx.2.trans_lt ht1⟩).continuousAt.continuousWithinAt) ?_
      intro x hx; rw [interior_Ioc] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht1⟩
      rw [(hd x hx').deriv]
      have hAx := A_pos hx'.1 hx'.2
      have a1 : A x < 1 := hA0 ▸ hAm hx' ⟨ht0, ht1⟩ hx.2
      have a2 : R x < E t₀ ^ 2 := hR0 ▸ R_strictMonoOn hx' ⟨ht0, ht1⟩ hx.2
      have a3 : E x ^ 2 < (E t₀ * (A x * √(A x))) ^ 2 := by
        rw [hsq x hx']; unfold R at a2; rwa [div_lt_iff₀ (by positivity)] at a2
      have hp : 0 < E t₀ * (A x * √(A x)) := by
        have := sqrt_pos.mpr hAx; positivity
      have a4 := lt_of_pow_lt_pow_left₀ 2 hp.le a3
      exact mul_pos (div_pos (by linarith) hx.1) (by rw [sub_pos, div_lt_one hp]; exact a4)
    exact this ⟨ha, hat.le⟩ ⟨ht0, le_rfl⟩ hat
  -- right of `t₀`
  have h2 : Psi (E t₀) t₀ < Psi (E t₀) b := by
    have : StrictMonoOn (Psi (E t₀)) (Ico t₀ 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico t₀ 1) (fun x hx =>
        (hd x ⟨ht0.trans_le hx.1, hx.2⟩).continuousAt.continuousWithinAt) ?_
      intro x hx; rw [interior_Ico] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans hx.1, hx.2⟩
      rw [(hd x hx').deriv]
      have hAx := A_pos hx'.1 hx'.2
      have a1 : 1 < A x := hA0 ▸ hAm ⟨ht0, ht1⟩ hx' hx.1
      have a2 : E t₀ ^ 2 < R x := hR0 ▸ R_strictMonoOn ⟨ht0, ht1⟩ hx' hx.1
      have a3 : (E t₀ * (A x * √(A x))) ^ 2 < E x ^ 2 := by
        rw [hsq x hx']; unfold R at a2; rwa [lt_div_iff₀ (by positivity)] at a2
      have hp : 0 < E t₀ * (A x * √(A x)) := by
        have := sqrt_pos.mpr hAx; positivity
      have a4 := lt_of_pow_lt_pow_left₀ 2 (E_pos hx'.1 hx'.2).le a3
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) hx'.1)
        (by rw [sub_neg, one_lt_div hp]; exact a4)
    exact this ⟨le_rfl, ht1⟩ ⟨htb.le, hb⟩ htb
  have ha1 := hat.trans ht1
  have hb0 := ht0.trans htb
  have hlog : ∀ x, 0 < x → x < 1 → log x + log (L x) - x = log (h x) := by
    intro x hx0 hx1
    have := L_pos hx0 hx1
    unfold h r
    rw [log_mul hx0.ne' (by positivity), log_mul (exp_pos _).ne' this.ne', log_exp]; ring
  have h3 := h1.trans h2
  unfold Psi at h3
  rw [hlog a ha ha1, hlog b hb0 hb, hab] at h3
  have hx := sqrt_pos.mpr (A_pos ha ha1)
  have hy := sqrt_pos.mpr (A_pos hb0 hb)
  have hAab : A a < A b := hAm ⟨ha, ha1⟩ ⟨hb0, hb⟩ (hat.trans htb)
  have hxy : √(A a) < √(A b) := sqrt_lt_sqrt (A_pos ha ha1).le hAab
  have h4 : √(A a) + 1 / √(A a) < √(A b) + 1 / √(A b) := by
    have : 0 < 2 / E t₀ := by positivity
    exact lt_of_mul_lt_mul_left (by linarith) this.le
  have h5 : 1 < √(A a) * √(A b) := by
    by_contra hcon
    push Not at hcon
    have : √(A b) + 1 / √(A b) ≤ √(A a) + 1 / √(A a) := by
      have e : √(A a) + 1 / √(A a) - (√(A b) + 1 / √(A b))
          = (√(A b) - √(A a)) * (1 - √(A a) * √(A b)) / (√(A a) * √(A b)) := by
        field_simp; ring
      have : 0 ≤ √(A a) + 1 / √(A a) - (√(A b) + 1 / √(A b)) := by
        rw [e]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    linarith
  calc (1 : ℝ) < (√(A a) * √(A b)) ^ 2 := by nlinarith
    _ = A a * A b := by rw [mul_pow, sq_sqrt (A_pos ha ha1).le, sq_sqrt (A_pos hb0 hb).le]

/-! ### A general zero-counting lemma -/

lemma exists_neg_left {G : ℝ → ℝ} {d m u : ℝ} (hd : 0 < d) (hG : HasDerivAt G d m)
    (h0 : G m = 0) (hu : u < m) : ∃ x ∈ Ioo u m, G x < 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hG).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ x in 𝓝[<] m, 0 < slope G m x :=
    h1.filter_mono (nhdsWithin_mono m fun x hx => ne_of_lt hx)
  obtain ⟨x, hx1, hx2⟩ := (h2.and (Ioo_mem_nhdsLT hu)).exists
  refine ⟨x, hx2, ?_⟩
  rw [slope_def_field, h0, sub_zero] at hx1
  by_contra hcon
  push Not at hcon
  have : G x / (x - m) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hcon (by linarith [hx2.2])
  linarith

lemma exists_pos_right {G : ℝ → ℝ} {d m w : ℝ} (hd : 0 < d) (hG : HasDerivAt G d m)
    (h0 : G m = 0) (hw : m < w) : ∃ x ∈ Ioo m w, 0 < G x := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hG).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ x in 𝓝[>] m, 0 < slope G m x :=
    h1.filter_mono (nhdsWithin_mono m fun x hx => ne_of_gt hx)
  obtain ⟨x, hx1, hx2⟩ := (h2.and (Ioo_mem_nhdsGT hw)).exists
  refine ⟨x, hx2, ?_⟩
  rw [slope_def_field, h0, sub_zero] at hx1
  by_contra hcon
  push Not at hcon
  have : G x / (x - m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcon (by linarith [hx2.1])
  linarith

/-- If every zero of `G` is crossed upwards and `G u > 0`, then `G` stays positive. -/
lemma pos_of_upcrossing {G : ℝ → ℝ} {u w : ℝ} (hc : ContinuousOn G (Icc u w)) (hu : 0 < G u)
    (hz : ∀ x ∈ Icc u w, G x = 0 → ∃ d > 0, HasDerivAt G d x) :
    ∀ y ∈ Icc u w, 0 < G y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hGy⟩ := hcon
  set S := Icc u w ∩ G ⁻¹' Iic 0 with hS
  have hcl : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨y, hy, hGy⟩
  have hbd : BddBelow S := ⟨u, fun x hx => hx.1.1⟩
  have hm : sInf S ∈ S := hcl.csInf_mem hne hbd
  set m := sInf S with hmdef
  have hum : u < m := by
    rcases hm.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; have := hm.2; rw [← h] at this; exact absurd this (not_le.mpr hu)
  have hsub : Icc u m ⊆ Icc u w := Icc_subset_Icc le_rfl hm.1.2
  obtain ⟨x, hx, hGx⟩ := intermediate_value_Icc' hum.le (hc.mono hsub) ⟨hm.2, hu.le⟩
  have hxm : x = m := le_antisymm hx.2 (csInf_le hbd ⟨hsub hx, hGx.le⟩)
  rw [hxm] at hGx
  obtain ⟨d, hd, hGd⟩ := hz m hm.1 hGx
  obtain ⟨z, hz1, hz2⟩ := exists_neg_left hd hGd hGx hum
  have : m ≤ z := csInf_le hbd ⟨hsub ⟨hz1.1.le, hz1.2.le⟩, hz2.le⟩
  linarith [hz1.2]

/-! ### Monotonicity and continuity of the auxiliary functions -/

lemma A_strictMonoOn : StrictMonoOn A (Ioo 0 1) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (E x / x) x := fun x hx => hasDerivAt_A hx.1 hx.2
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_of_hasDerivAt hd) ?_
  intro x hx; rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]; exact div_pos (E_pos hx.1 hx.2) hx.1

lemma r_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : r y < r x := by
  unfold r
  have h1 : exp (-y) < exp (-x) := exp_lt_exp.mpr (by linarith)
  have h2 : L y < L x := by unfold L; linarith [log_lt_log hx hxy]
  exact mul_lt_mul h1 h2.le (L_pos (hx.trans hxy) hy) (exp_pos _).le

lemma h_eq (t : ℝ) : h t = exp (-t) * negMulLog t := by
  unfold h r L negMulLog; ring

lemma continuous_h : Continuous h := by
  have : h = fun t => exp (-t) * negMulLog t := funext h_eq
  rw [this]; fun_prop

lemma continuousAt_r (h0 : 0 < t) : ContinuousAt r t := by
  have h1 : ContinuousAt L t := (hasDerivAt_L h0).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => exp (-t)) t := by fun_prop
  exact h2.mul h1

/-- The parameter `t₀` of the paper: `A t₀ = 1`. -/
structure IsT0 (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  lt_one : t₀ < 1
  A_eq : A t₀ = 1

lemma h_mono_left (ht : IsT0 t₀) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ t₀) :
    h x < h y := by
  have : StrictMonoOn h (Ioc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 t₀) continuous_h.continuousOn ?_
    intro z hz; rw [interior_Ioc] at hz
    have hz1 := hz.2.trans ht.lt_one
    rw [(hasDerivAt_h hz.1 hz1).deriv]
    have := A_strictMonoOn ⟨hz.1, hz1⟩ ⟨ht.pos, ht.lt_one⟩ hz.2
    rw [ht.A_eq] at this
    exact mul_pos (r_pos hz.1 hz1) (by linarith)
  exact this ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

lemma h_anti_right (ht : IsT0 t₀) {x y : ℝ} (hx : t₀ ≤ x) (hxy : x < y) (hy : y < 1) :
    h y < h x := by
  have : StrictAntiOn h (Ico t₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico t₀ 1) continuous_h.continuousOn ?_
    intro z hz; rw [interior_Ico] at hz
    have hz0 := ht.pos.trans hz.1
    rw [(hasDerivAt_h hz0 hz.2).deriv]
    have := A_strictMonoOn ⟨ht.pos, ht.lt_one⟩ ⟨hz0, hz.2⟩ hz.1
    rw [ht.A_eq] at this
    exact mul_neg_of_pos_of_neg (r_pos hz0 hz.2) (by linarith)
  exact this ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ hxy

/-- The upper parameter bound `c₁`. -/
def c1 (t₀ : ℝ) : ℝ := t₀ * (1 - t₀) * exp t₀

lemma L_t0 (ht : IsT0 t₀) : L t₀ * (1 - t₀) = 1 := by
  have hL := L_pos ht.pos ht.lt_one
  have := ht.A_eq; unfold A at this
  have h2 : 1 - t₀ = 1 / L t₀ := by linarith
  rw [h2]; field_simp

lemma c1_mul_r (ht : IsT0 t₀) : c1 t₀ * r t₀ = t₀ := by
  unfold c1 r
  have h1 : exp t₀ * exp (-t₀) = 1 := by rw [← exp_add]; simp
  have h2 := L_t0 ht
  calc t₀ * (1 - t₀) * exp t₀ * (exp (-t₀) * L t₀)
      = t₀ * (exp t₀ * exp (-t₀)) * (L t₀ * (1 - t₀)) := by ring
    _ = t₀ := by rw [h1, h2]; ring

lemma c1_pos (ht : IsT0 t₀) : 0 < c1 t₀ :=
  mul_pos (mul_pos ht.pos (by linarith [ht.lt_one])) (exp_pos _)

/-! ### Two-cycles -/

/-- `{-a, -b}` is a 2-cycle of `f c` in `(-1, 0)`, with `a < b`. -/
structure IsCycle (c a b : ℝ) : Prop where
  a_pos : 0 < a
  a_lt_b : a < b
  b_lt_one : b < 1
  map_a : f c (-a) = -b
  map_b : f c (-b) = -a

lemma IsCycle.eq_b (H : IsCycle c a b) : c * r a = b := by
  have := H.map_a; rw [f_neg] at this; linarith

lemma IsCycle.eq_a (H : IsCycle c a b) : c * r b = a := by
  have := H.map_b; rw [f_neg] at this; linarith

lemma IsCycle.h_eq (H : IsCycle c a b) : h a = h b := by
  have e1 := H.eq_a
  have e2 := H.eq_b
  unfold h
  calc a * r a = c * r b * r a := by rw [e1]
    _ = c * r a * r b := by ring
    _ = b * r b := by rw [e2]

lemma IsCycle.around (ht : IsT0 t₀) (H : IsCycle c a b) : a < t₀ ∧ t₀ < b := by
  constructor
  · by_contra hc; push Not at hc
    have := h_anti_right ht hc H.a_lt_b H.b_lt_one
    linarith [H.h_eq]
  · by_contra hc; push Not at hc
    have := h_mono_left ht H.a_pos H.a_lt_b hc
    linarith [H.h_eq]

/-- Zeros of `F c` in `(t₀, 1)` are the outer points of 2-cycles. -/
def F (c y : ℝ) : ℝ := h (c * r y) - h y

lemma isCycle_of_zero (ht : IsT0 t₀) (hc : 0 < c) (hb : t₀ < b) (hb1 : b < 1)
    (hs : c * r b < t₀) (hF : F c b = 0) : IsCycle c (c * r b) b := by
  have hb0 := ht.pos.trans hb
  have hrb := r_pos hb0 hb1
  have ha : 0 < c * r b := by positivity
  refine ⟨ha, hs.trans hb, hb1, ?_, by rw [f_neg]⟩
  rw [f_neg]
  have h1 : c * r b * r (c * r b) = b * r b := by
    have : h (c * r b) = h b := by unfold F at hF; linarith
    simpa [h] using this
  have : c * r (c * r b) = b := by
    have h2 : r b * (c * r (c * r b)) = r b * b := by linarith
    exact mul_left_cancel₀ hrb.ne' h2
  rw [this]

lemma IsCycle.zero (H : IsCycle c a b) : F c b = 0 := by
  unfold F; rw [H.eq_a, H.h_eq]; ring

lemma continuousOn_F (c : ℝ) {u w : ℝ} (hu : 0 < u) : ContinuousOn (F c) (Icc u w) := by
  intro x hx
  have hx0 := hu.trans_le hx.1
  have h1 : ContinuousAt (fun y => h (c * r y)) x :=
    ContinuousAt.comp (g := h) continuous_h.continuousAt (continuousAt_const.mul (continuousAt_r hx0))
  exact (h1.sub continuous_h.continuousAt).continuousWithinAt

/-- At a zero with `c * r y < t₀`, `F c` has positive derivative (from Lemma 3). -/
lemma F_deriv_pos (ht : IsT0 t₀) (hc : 0 < c) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1)
    (hs : c * r y < t₀) (hF : F c y = 0) : ∃ d > 0, HasDerivAt (F c) d y := by
  have hy0 := ht.pos.trans hy
  have hry := r_pos hy0 hy1
  have ha0 : 0 < c * r y := by positivity
  have ha1 := hs.trans ht.lt_one
  have hh : h (c * r y) = h y := by unfold F at hF; linarith
  have hA := multiplier_gt_one ha0 hs hy hy1 ht.A_eq hh
  have d1 := (hasDerivAt_h ha0 ha1).comp y ((hasDerivAt_r hy0 hy1).const_mul c)
  have d2 := d1.sub (hasDerivAt_h hy0 hy1)
  refine ⟨h y / y * (A (c * r y) * A y - 1),
    mul_pos (div_pos (h_pos hy0 hy1) hy0) (by linarith), ?_⟩
  refine HasDerivAt.congr_deriv d2 ?_
  have e1 : r (c * r y) * (1 - A (c * r y)) * (c * -(r y * A y / y))
      = -(h (c * r y)) * (1 - A (c * r y)) * A y / y := by unfold h; ring
  have e2 : r y * (1 - A y) = h y * (1 - A y) / y := by unfold h; field_simp
  rw [e1, e2, hh]; ring

/-- Once `F c` is positive it stays positive up to `1`. -/
lemma F_pos_of_pos (ht : IsT0 t₀) (hc : 0 < c) {u : ℝ} (hu : t₀ < u) (hs : c * r u ≤ t₀)
    (hF : 0 < F c u) {y : ℝ} (huy : u ≤ y) (hy : y < 1) : 0 < F c y := by
  refine pos_of_upcrossing (continuousOn_F c (ht.pos.trans hu)) hF ?_ y ⟨huy, le_rfl⟩
  intro x hx hFx
  have hux : u < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hx1 := hx.2.trans_lt hy
  refine F_deriv_pos ht hc (hu.trans hux) hx1 ?_ hFx
  exact (mul_lt_mul_of_pos_left (r_strictAnti (ht.pos.trans hu) hux hx1) hc).trans_le hs

lemma F_pos_of_zero (ht : IsT0 t₀) (hc : 0 < c) {u : ℝ} (hu : t₀ < u) (hs : c * r u < t₀)
    (hF : F c u = 0) {y : ℝ} (huy : u < y) (hy : y < 1) : 0 < F c y := by
  obtain ⟨d, hd, hD⟩ := F_deriv_pos ht hc hu (huy.trans hy) hs hF
  obtain ⟨x, hx, hFx⟩ := exists_pos_right hd hD hF huy
  refine F_pos_of_pos ht hc (hu.trans hx.1) ?_ hFx hx.2.le hy
  exact ((mul_lt_mul_of_pos_left
    (r_strictAnti (ht.pos.trans hu) hx.1 (hx.2.trans hy)) hc).trans hs).le

/-- Uniqueness of the 2-cycle. -/
theorem IsCycle.unique (ht : IsT0 t₀) (hc : 0 < c) {a' b' : ℝ} (H : IsCycle c a b)
    (H' : IsCycle c a' b') : a = a' ∧ b = b' := by
  have key : ∀ {a b a' b' : ℝ}, IsCycle c a b → IsCycle c a' b' → ¬ b < b' := by
    intro a b a' b' H H' hlt
    have := F_pos_of_zero ht hc (H.around ht).2 (by rw [H.eq_a]; exact (H.around ht).1)
      H.zero hlt H'.b_lt_one
    rw [H'.zero] at this; exact lt_irrefl _ this
  have hb : b = b' := le_antisymm (not_lt.mp (key H' H)) (not_lt.mp (key H H'))
  exact ⟨by rw [← H.eq_a, ← H'.eq_a, hb], hb⟩

/-- `b(c)` is strictly decreasing. -/
theorem IsCycle.anti (ht : IsT0 t₀) (hc : 0 < c) {c' a' b' : ℝ} (hcc : c < c')
    (H : IsCycle c a b) (H' : IsCycle c' a' b') : b' < b := by
  by_contra hcon
  push Not at hcon
  have hb0 := H.a_pos.trans H.a_lt_b
  have hb0' := H'.a_pos.trans H'.a_lt_b
  have h1 : 0 ≤ F c b' := by
    rcases hcon.lt_or_eq with h | h
    · exact (F_pos_of_zero ht hc (H.around ht).2 (by rw [H.eq_a]; exact (H.around ht).1)
        H.zero h H'.b_lt_one).le
    · rw [← h, H.zero]
  have hr := r_pos hb0' H'.b_lt_one
  have h2 : c * r b' < a' := by
    rw [← H'.eq_a]; exact mul_lt_mul_of_pos_right hcc hr
  have h3 := h_mono_left ht (by positivity) h2 (H'.around ht).1.le
  have h4 := H'.h_eq
  unfold F at h1; linarith

/-- For small `x`, `x < c`-times the relevant quantity: `F c` is positive near `1`. -/
lemma F_pos_near_one (hc : 0 < c) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hs : c * r y ≤ exp (-(exp 1 / c))) : 0 < F c y := by
  have hry := r_pos hy0 hy1
  set x := c * r y with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := hs.trans_lt (by rw [exp_lt_one_iff]; have := exp_pos 1; simp; positivity)
  have hL : exp 1 / c ≤ L x := by
    unfold L
    have := log_le_log hx0 hs
    rw [log_exp] at this; linarith
  have h1 : exp (-1) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
  have h2 : 1 ≤ c * (exp (-x) * L x) := by
    calc (1 : ℝ) = c * (exp (-1) * (exp 1 / c)) := by
          have : exp (-1 : ℝ) * exp 1 = 1 := by rw [← exp_add]; simp
          field_simp; linarith
      _ ≤ c * (exp (-x) * L x) := by
          have : 0 < exp 1 / c := by positivity
          gcongr
  unfold F h
  rw [← hx]
  have h3 : r x = exp (-x) * L x := rfl
  rw [← h3] at h2
  have h4 : r y ≤ x * r x := by
    calc r y = r y * 1 := by ring
      _ ≤ r y * (c * r x) := by gcongr
      _ = x * r x := by rw [hx]; ring
  nlinarith

lemma exists_near_one (c : ℝ) {u ε : ℝ} (hu : u < 1) (hε : 0 < ε) :
    ∃ y ∈ Ioo u 1, c * r y ≤ ε := by
  have h1 : Tendsto (fun y => c * r y) (𝓝 1) (𝓝 (c * r 1)) :=
    (continuousAt_const.mul (continuousAt_r one_pos))
  have h2 : c * r 1 = 0 := by simp [r, L]
  rw [h2] at h1
  have h3 : ∀ᶠ y in 𝓝[<] (1 : ℝ), c * r y < ε :=
    (h1.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, hy'⟩ := (h3.and (Ioo_mem_nhdsLT hu)).exists
  exact ⟨y, hy', hy.le⟩

lemma mul_r_lt (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c ≤ c1 t₀) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) :
    c * r y < t₀ := by
  have h1 := r_strictAnti ht.pos hy hy1
  have h2 := r_pos ht.pos ht.lt_one
  calc c * r y < c * r t₀ := mul_lt_mul_of_pos_left h1 hc
    _ ≤ c1 t₀ * r t₀ := by gcongr
    _ = t₀ := c1_mul_r ht

lemma F_t0_neg (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) : F c t₀ < 0 := by
  have h2 := r_pos ht.pos ht.lt_one
  have h1 : c * r t₀ < t₀ := by
    calc c * r t₀ < c1 t₀ * r t₀ := mul_lt_mul_of_pos_right hc1 h2
      _ = t₀ := c1_mul_r ht
  have := h_mono_left ht (by positivity) h1 le_rfl
  unfold F; linarith

/-- **Theorem 4, existence.** -/
theorem exists_cycle (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) : ∃ a b, IsCycle c a b := by
  obtain ⟨y, hy, hys⟩ := exists_near_one c ht.lt_one (exp_pos (-(exp 1 / c)))
  have hF := F_pos_near_one hc (ht.pos.trans hy.1) hy.2 hys
  obtain ⟨b, hb, hFb⟩ := intermediate_value_Icc hy.1.le (continuousOn_F c ht.pos)
    ⟨(F_t0_neg ht hc hc1).le, hF.le⟩
  have hbt : t₀ < b := lt_of_le_of_ne hb.1 (by
    rintro rfl; have := F_t0_neg ht hc hc1; linarith)
  have hb1 := hb.2.trans_lt hy.2
  exact ⟨_, b, isCycle_of_zero ht hc hbt hb1 (mul_r_lt ht hc hc1.le hbt hb1) hFb⟩

/-- For `c > c₁`, `F c > 0` wherever `c * r y < t₀`. -/
lemma F_pos_above (ht : IsT0 t₀) (hc1 : c1 t₀ < c) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1)
    (hs : c * r y < t₀) : 0 < F c y := by
  have hc := (c1_pos ht).trans hc1
  have h2 := r_pos ht.pos ht.lt_one
  have h1 : t₀ < c * r t₀ := by
    calc t₀ = c1 t₀ * r t₀ := (c1_mul_r ht).symm
      _ < c * r t₀ := mul_lt_mul_of_pos_right hc1 h2
  have hcont : ContinuousOn (fun y => c * r y) (Icc t₀ y) := fun x hx =>
    (continuousAt_const.mul (continuousAt_r (ht.pos.trans_le hx.1))).continuousWithinAt
  obtain ⟨u, hu, hcu⟩ := intermediate_value_Icc' hy.le hcont ⟨hs.le, h1.le⟩
  simp only at hcu
  have hut : t₀ < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith)
  have hu1 := hu.2.trans_lt hy1
  have hFu : 0 < F c u := by
    unfold F; rw [hcu]; linarith [h_anti_right ht le_rfl hut hu1]
  exact F_pos_of_pos ht hc hut hcu.le hFu hu.2 hy1

/-- At `c = c₁` there is no zero either. -/
lemma F_c1_pos (ht : IsT0 t₀) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) : 0 < F (c1 t₀) y := by
  have hc := c1_pos ht
  have nonneg : ∀ {x : ℝ}, t₀ < x → x < 1 → 0 ≤ F (c1 t₀) x := by
    intro x hx hx1
    have hcont : Continuous (fun c => F c x) := by
      unfold F; exact (continuous_h.comp (by fun_prop)).sub continuous_const
    have h1 : Tendsto (fun c => F c x) (𝓝[>] (c1 t₀)) (𝓝 (F (c1 t₀) x)) :=
      (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ c in 𝓝[>] (c1 t₀), c * r x < t₀ := by
      have : Tendsto (fun c => c * r x) (𝓝 (c1 t₀)) (𝓝 (c1 t₀ * r x)) :=
        (by fun_prop : Continuous fun c : ℝ => c * r x).tendsto _
      exact (this.eventually (gt_mem_nhds (mul_r_lt ht hc le_rfl hx hx1))).filter_mono
        nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [h2, self_mem_nhdsWithin] with c hcx hcc
    exact (F_pos_above ht hcc hx hx1 hcx).le
  rcases (nonneg hy hy1).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨d, hd, hD⟩ := F_deriv_pos ht hc hy hy1 (mul_r_lt ht hc le_rfl hy hy1) h.symm
    obtain ⟨x, hx, hFx⟩ := exists_neg_left hd hD h.symm hy
    linarith [nonneg hx.1 (hx.2.trans hy1)]

/-- **Theorem 4, non-existence for `c ≥ c₁`.** -/
theorem no_cycle (ht : IsT0 t₀) (hc1 : c1 t₀ ≤ c) : ¬ ∃ a b, IsCycle c a b := by
  rintro ⟨a, b, H⟩
  obtain ⟨hat, hbt⟩ := H.around ht
  rcases hc1.lt_or_eq with h | h
  · have := F_pos_above ht h hbt H.b_lt_one (by rw [H.eq_a]; exact hat)
    rw [H.zero] at this; exact lt_irrefl _ this
  · have := F_c1_pos ht hbt H.b_lt_one
    rw [h, H.zero] at this; exact lt_irrefl _ this

lemma hasDerivAt_f (c : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (f c) (-(c * r t * A t / t)) (-t) := by
  have e : f c = fun x => -(c * r (-x)) := by
    funext x; have := f_neg c (-x); rwa [neg_neg] at this
  rw [e]
  have d1 : HasDerivAt r (-(r t * A t / t)) (- -t) := by rw [neg_neg]; exact hasDerivAt_r h0 h1
  have := ((d1.comp (-t) (hasDerivAt_neg (-t))).const_mul c).neg
  refine HasDerivAt.congr_deriv this ?_
  ring

/-- The multiplier of the 2-cycle is `A a * A b`, and it exceeds `1`. -/
theorem IsCycle.repelling (ht : IsT0 t₀) (H : IsCycle c a b) :
    HasDerivAt (fun x => f c (f c x)) (A a * A b) (-b) ∧ 1 < A a * A b := by
  have hb0 := H.a_pos.trans H.a_lt_b
  have ha1 := H.a_lt_b.trans H.b_lt_one
  refine ⟨?_, multiplier_gt_one H.a_pos (H.around ht).1 (H.around ht).2 H.b_lt_one ht.A_eq H.h_eq⟩
  have d1 := hasDerivAt_f c hb0 H.b_lt_one
  have d2 := hasDerivAt_f c H.a_pos ha1
  rw [← H.map_b] at d2
  have := d2.comp (-b) d1
  refine HasDerivAt.congr_deriv this ?_
  rw [H.eq_a, H.eq_b]
  have := H.a_pos.ne'
  field_simp

/-! ### The fixed point (Theorem 1) -/

/-- `-s` is a fixed point of `f c` in `(-1, 0)`. -/
structure IsFixed (c s : ℝ) : Prop where
  pos : 0 < s
  lt_one : s < 1
  map : f c (-s) = -s

lemma IsFixed.eq {s : ℝ} (H : IsFixed c s) : c * r s = s := by
  have := H.map; rw [f_neg] at this; linarith

/-- **Theorem 1**, existence and uniqueness. -/
theorem existsUnique_fixed (hc : 0 < c) : ∃! s, IsFixed c s := by
  set u := exp (-(exp 1 / c)) with hu
  have hu0 : 0 < u := exp_pos _
  have hu1 : u < 1 := by rw [hu, exp_lt_one_iff]; have := exp_pos 1; simp; positivity
  have hcu : 1 ≤ c * r u := by
    have hL : L u = exp 1 / c := by unfold L; rw [hu, log_exp]; ring
    have h1 : exp (-1) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    unfold r; rw [hL]
    calc (1 : ℝ) = c * (exp (-1) * (exp 1 / c)) := by
          have : exp (-1 : ℝ) * exp 1 = 1 := by rw [← exp_add]; simp
          field_simp; linarith
      _ ≤ c * (exp (-u) * (exp 1 / c)) := by gcongr
  obtain ⟨w, hw, hcw⟩ := exists_near_one c hu1 hu0
  have hcont : ContinuousOn (fun y => c * r y - y) (Icc u w) := fun x hx =>
    ((continuousAt_const.mul (continuousAt_r (hu0.trans_le hx.1))).sub
      continuousAt_id).continuousWithinAt
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hw.1.le hcont
    (show (0 : ℝ) ∈ Icc (c * r w - w) (c * r u - u) from ⟨by linarith [hw.1], by linarith⟩)
  simp only at hs0
  have hsp := hu0.trans_le hs.1
  refine ⟨s, ⟨hsp, hs.2.trans_lt hw.2, by rw [f_neg]; linarith⟩, ?_⟩
  intro s' H'
  have hs1 := hs.2.trans_lt hw.2
  have e' := H'.eq
  rcases lt_trichotomy s' s with h | h | h
  · have := mul_lt_mul_of_pos_left (r_strictAnti H'.pos h hs1) hc; linarith
  · exact h
  · have := mul_lt_mul_of_pos_left (r_strictAnti hsp h H'.lt_one) hc; linarith

/-- **Theorem 1**, the multiplier. -/
theorem IsFixed.hasDerivAt {s : ℝ} (H : IsFixed c s) : HasDerivAt (f c) (-A s) (-s) := by
  refine (hasDerivAt_f c H.pos H.lt_one).congr_deriv ?_
  rw [H.eq]; have := H.pos.ne'; field_simp

lemma IsFixed.lt_t0_iff (ht : IsT0 t₀) (hc : 0 < c) {s : ℝ} (H : IsFixed c s) :
    s < t₀ ↔ c < c1 t₀ := by
  have hr := r_pos ht.pos ht.lt_one
  have e := H.eq
  have e1 := c1_mul_r ht
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left (r_strictAnti H.pos h ht.lt_one) hc
    exact lt_of_mul_lt_mul_right (by linarith) hr.le
  · intro h
    by_contra hcon; push Not at hcon
    have h1 : c * r s ≤ c * r t₀ := by
      rcases hcon.lt_or_eq with h' | h'
      · exact (mul_lt_mul_of_pos_left (r_strictAnti ht.pos h' H.lt_one) hc).le
      · rw [h']
    have := mul_lt_mul_of_pos_right h hr
    linarith

/-- **Theorem 1**, the fixed point is attracting iff `c < c₁`. -/
theorem IsFixed.attracting_iff (ht : IsT0 t₀) (hc : 0 < c) {s : ℝ} (H : IsFixed c s) :
    |deriv (f c) (-s)| < 1 ↔ c < c1 t₀ := by
  rw [H.hasDerivAt.deriv, abs_neg, abs_of_pos (A_pos H.pos H.lt_one), ← H.lt_t0_iff ht hc,
    ← ht.A_eq]
  exact A_strictMonoOn.lt_iff_lt ⟨H.pos, H.lt_one⟩ ⟨ht.pos, ht.lt_one⟩

/-! ### Convergence to the fixed point (Corollary 5) -/

lemma IsFixed.between (hc : 0 < c) {s : ℝ} (S : IsFixed c s) (H : IsCycle c a b) :
    a < s ∧ s < b := by
  have hb0 := H.a_pos.trans H.a_lt_b
  constructor
  · by_contra hcon; push Not at hcon
    have : c * r a ≤ c * r s := by
      rcases hcon.lt_or_eq with h | h
      · exact (mul_lt_mul_of_pos_left (r_strictAnti S.pos h (H.a_lt_b.trans H.b_lt_one)) hc).le
      · rw [h]
    rw [H.eq_b, S.eq] at this; linarith [H.a_lt_b]
  · by_contra hcon; push Not at hcon
    have : c * r s ≤ c * r b := by
      rcases hcon.lt_or_eq with h | h
      · exact (mul_lt_mul_of_pos_left (r_strictAnti hb0 h S.lt_one) hc).le
      · rw [h]
    rw [H.eq_a, S.eq] at this; linarith [H.a_lt_b]

/-- Every orbit starting in `(-b, -s)` converges to the fixed point. -/
theorem tendsto_fixed (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) {s : ℝ} (S : IsFixed c s)
    (H : IsCycle c a b) {x : ℝ} (hx : x ∈ Ioo s b) :
    Tendsto (fun n => (f c)^[n] (-x)) atTop (𝓝 (-s)) := by
  set g : ℝ → ℝ := fun y => c * r (c * r y) with hg
  have hst : s < t₀ := (S.lt_t0_iff ht hc).mpr hc1
  -- one step of `g`
  have step : ∀ y ∈ Ioo s b, g y ∈ Ioo s b ∧ g y < y := by
    intro y hy
    have hy0 := S.pos.trans hy.1
    have hy1 := hy.2.trans H.b_lt_one
    have h1 : c * r y < s := by
      have := mul_lt_mul_of_pos_left (r_strictAnti S.pos hy.1 hy1) hc; rwa [S.eq] at this
    have h2 : a < c * r y := by
      have := mul_lt_mul_of_pos_left (r_strictAnti hy0 hy.2 H.b_lt_one) hc; rwa [H.eq_a] at this
    have h3 : s < g y := by
      have := mul_lt_mul_of_pos_left (r_strictAnti (H.a_pos.trans h2) h1 S.lt_one) hc
      rwa [S.eq] at this
    have h4 : g y < b := by
      have := mul_lt_mul_of_pos_left (r_strictAnti H.a_pos h2 (h1.trans S.lt_one)) hc
      rwa [H.eq_b] at this
    refine ⟨⟨h3, h4⟩, ?_⟩
    have hF : F c y < 0 := by
      by_cases hyt : y ≤ t₀
      · have := h_mono_left ht (H.a_pos.trans h2) (h1.trans hy.1) hyt
        unfold F; linarith
      · push Not at hyt
        have hs := mul_r_lt ht hc hc1.le hyt hy1
        by_contra hcon; push Not at hcon
        have : 0 < F c b := by
          rcases hcon.lt_or_eq with h | h
          · exact F_pos_of_pos ht hc hyt hs.le h hy.2.le H.b_lt_one
          · exact F_pos_of_zero ht hc hyt hs h.symm hy.2 H.b_lt_one
        rw [H.zero] at this; exact lt_irrefl _ this
    have e : F c y = r y * (g y - y) := by unfold F h; rw [hg]; ring
    rw [e] at hF
    have := r_pos hy0 hy1
    by_contra hcon; push Not at hcon
    have : 0 ≤ r y * (g y - y) := mul_nonneg this.le (by linarith)
    linarith
  have mem : ∀ n, g^[n] x ∈ Ioo s b := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step _ ih).1
  have anti : Antitone fun n => g^[n] x := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [Function.iterate_succ_apply']; exact (step _ (mem n)).2.le
  have bdd : BddBelow (range fun n => g^[n] x) := ⟨s, by rintro _ ⟨n, rfl⟩; exact (mem n).1.le⟩
  have lim := tendsto_atTop_ciInf anti bdd
  set l := ⨅ n, g^[n] x with hl
  have hsl : s ≤ l := le_ciInf fun n => (mem n).1.le
  have hlb : l < b := (ciInf_le bdd 0).trans_lt hx.2
  have hl0 := S.pos.trans_le hsl
  have hrl := r_pos hl0 (hlb.trans H.b_lt_one)
  have hgc : ContinuousAt g l :=
    continuousAt_const.mul (ContinuousAt.comp (g := r) (continuousAt_r (by positivity))
      (continuousAt_const.mul (continuousAt_r hl0)))
  have hgl : g l = l := by
    have h1 : Tendsto (fun n => g (g^[n] x)) atTop (𝓝 (g l)) := hgc.tendsto.comp lim
    have h2 : Tendsto (fun n => g^[n + 1] x) atTop (𝓝 l) := lim.comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [Function.iterate_succ_apply']
  have hls : l = s := by
    rcases hsl.lt_or_eq with h | h
    · have := (step l ⟨h, hlb⟩).2; linarith
    · exact h.symm
  rw [hls] at lim
  -- back to `f`
  have even : ∀ n, (f c)^[2 * n] (-x) = -(g^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Function.iterate_succ_apply', f_neg, f_neg]
  have le : Tendsto (fun n => (f c)^[2 * n] (-x)) atTop (𝓝 (-s)) :=
    (lim.neg).congr fun n => (even n).symm
  have lo : Tendsto (fun n => (f c)^[2 * n + 1] (-x)) atTop (𝓝 (-s)) := by
    have h1 := S.hasDerivAt.continuousAt.tendsto.comp le
    rw [S.map] at h1
    refine h1.congr fun n => ?_
    rw [Function.iterate_succ_apply']; rfl
  rw [Metric.tendsto_atTop] at le lo ⊢
  intro ε hε
  obtain ⟨N1, h1⟩ := le ε hε
  obtain ⟨N2, h2⟩ := lo ε hε
  refine ⟨2 * (N1 + N2) + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h1 k (by omega)
  · exact h2 k (by omega)

/-- **Corollary 5**: every orbit starting in `(-b, -a)` converges to the fixed point. -/
theorem tendsto_fixed_all (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) {s : ℝ}
    (S : IsFixed c s) (H : IsCycle c a b) {x : ℝ} (hx : x ∈ Ioo (-b) (-a)) :
    Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) := by
  have hs := S.between hc H
  rcases lt_trichotomy x (-s) with h | h | h
  · have := tendsto_fixed ht hc hc1 S H (x := -x) ⟨by linarith, by linarith [hx.1]⟩
    rwa [neg_neg] at this
  · subst h
    have : ∀ n, (f c)^[n] (-s) = -s := fun n => Function.iterate_fixed S.map n
    simp only [this]; exact tendsto_const_nhds
  · have ha : a < -x := by linarith [hx.2]
    have hxs : -x < s := by linarith
    have h0 := H.a_pos.trans ha
    have e : f c x = -(c * r (-x)) := by have := f_neg c (-x); rwa [neg_neg] at this
    have h1 : s < c * r (-x) := by
      have := mul_lt_mul_of_pos_left (r_strictAnti h0 hxs S.lt_one) hc
      rwa [S.eq] at this
    have h2 : c * r (-x) < b := by
      have := mul_lt_mul_of_pos_left (r_strictAnti H.a_pos ha (hxs.trans S.lt_one)) hc
      rwa [H.eq_b] at this
    have := tendsto_fixed ht hc hc1 S H (x := c * r (-x)) ⟨h1, h2⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    refine this.congr fun n => ?_
    rw [Function.iterate_succ_apply, e]

/-! ### Continuity and limits of `b(c)` -/

/-- Every `y ∈ (t₀, 1)` is the outer point of a 2-cycle for some `c ∈ (0, c₁)`. -/
lemma exists_c_of_b (ht : IsT0 t₀) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) :
    ∃ c ∈ Ioo 0 (c1 t₀), ∃ a, IsCycle c a y := by
  have hy0 := ht.pos.trans hy
  have hr := r_pos hy0 hy1
  have h0 : h 0 = 0 := by simp [h]
  obtain ⟨a, ha, hay⟩ := intermediate_value_Icc ht.pos.le (continuous_h.continuousOn (s := Icc 0 t₀))
    (show h y ∈ Icc (h 0) (h t₀) from
      ⟨by rw [h0]; exact (h_pos hy0 hy1).le, (h_anti_right ht le_rfl hy hy1).le⟩)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (by
    rintro rfl; rw [h0] at hay; linarith [h_pos hy0 hy1])
  have hat : a < t₀ := lt_of_le_of_ne ha.2 (by
    rintro rfl; linarith [h_anti_right ht le_rfl hy hy1])
  have hc : 0 < a / r y := by positivity
  have e : a / r y * r y = a := by field_simp
  have H := isCycle_of_zero ht hc hy hy1 (by rw [e]; exact hat)
    (by unfold F; rw [e, hay]; ring)
  refine ⟨a / r y, ⟨hc, ?_⟩, _, H⟩
  by_contra hcon
  exact no_cycle ht (not_lt.mp hcon) ⟨_, _, H⟩

/-- `B` assigns to every `c ∈ (0, c₁)` the outer point `b(c)` of its 2-cycle. -/
def IsB (t₀ : ℝ) (B : ℝ → ℝ) : Prop := ∀ c ∈ Ioo 0 (c1 t₀), ∃ a, IsCycle c a (B c)

/-- Such a function exists, so the following statements are not vacuous. -/
lemma exists_isB (ht : IsT0 t₀) : ∃ B, IsB t₀ B := by
  have : ∀ c, ∃ b, c ∈ Ioo 0 (c1 t₀) → ∃ a, IsCycle c a b := by
    intro c
    by_cases hc : c ∈ Ioo 0 (c1 t₀)
    · obtain ⟨a, b, H⟩ := exists_cycle ht hc.1 hc.2
      exact ⟨b, fun _ => ⟨a, H⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose B hB using this
  exact ⟨B, hB⟩

variable {B : ℝ → ℝ}

lemma IsB.strictAntiOn (ht : IsT0 t₀) (hB : IsB t₀ B) : StrictAntiOn B (Ioo 0 (c1 t₀)) := by
  intro x hx y hy hxy
  obtain ⟨a, H⟩ := hB x hx
  obtain ⟨a', H'⟩ := hB y hy
  exact H.anti ht hx.1 hxy H'

lemma IsB.surj (ht : IsT0 t₀) (hB : IsB t₀ B) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) :
    ∃ c ∈ Ioo 0 (c1 t₀), B c = y := by
  obtain ⟨c, hc, a, H⟩ := exists_c_of_b ht hy hy1
  obtain ⟨a', H'⟩ := hB c hc
  exact ⟨c, hc, (H'.unique ht hc.1 H).2⟩

lemma IsB.mem (ht : IsT0 t₀) (hB : IsB t₀ B) (hc : c ∈ Ioo 0 (c1 t₀)) : B c ∈ Ioo t₀ 1 := by
  obtain ⟨a, H⟩ := hB c hc
  exact ⟨(H.around ht).2, H.b_lt_one⟩

/-- **Theorem 4**: `b(c)` is continuous. -/
theorem continuousOn_b (ht : IsT0 t₀) (hB : IsB t₀ B) : ContinuousOn B (Ioo 0 (c1 t₀)) := by
  intro c hc
  refine ContinuousAt.continuousWithinAt ?_
  have hm := hB.mem ht hc
  have anti := hB.strictAntiOn ht
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hu hm.1)
    obtain ⟨d, hd, e⟩ := hB.surj ht ((le_max_right _ _).trans_lt hy1) (hy2.trans hm.2)
    have hcd : c < d := by
      by_contra hcon
      have := anti.antitoneOn hd hc (not_lt.mp hcon); rw [e] at this; linarith
    filter_upwards [Ioo_mem_nhds hc.1 hcd] with x hx
    have := anti ⟨hx.1, hx.2.trans hd.2⟩ hd hx.2
    rw [e] at this
    exact ((le_max_left _ _).trans_lt hy1).trans this
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hu hm.2)
    obtain ⟨d, hd, e⟩ := hB.surj ht (hm.1.trans hy1) (hy2.trans_le (min_le_right _ _))
    have hdc : d < c := by
      by_contra hcon
      have := anti.antitoneOn hc hd (not_lt.mp hcon); rw [e] at this; linarith
    filter_upwards [Ioo_mem_nhds hdc hc.2] with x hx
    have := anti hd ⟨hd.1.trans hx.1, hx.2⟩ hx.1
    rw [e] at this
    exact this.trans (hy2.trans_le (min_le_left _ _))

/-- A continuous solution `y = B x` of `G (x, y) = 0` is differentiable where `∂G/∂y ≠ 0`. -/
lemma hasDerivAt_of_implicit {G : ℝ × ℝ → ℝ} {x p q : ℝ} (hB : ContinuousAt B x) (hq : q ≠ 0)
    (hG : HasFDerivAt G (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, B x)) (h0 : ∀ᶠ z in 𝓝 x, G (z, B z) = 0) : HasDerivAt B (-p / q) x := by
  have hq' := abs_pos.mpr hq
  have hc : Tendsto (fun z => (z, B z)) (𝓝 x) (𝓝 (x, B x)) :=
    (continuousAt_id.prodMk hB).tendsto
  have h1 := hG.isLittleO.comp_tendsto hc
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- `δ` is chosen such that the error term can be absorbed
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * |p / q| + 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 2) (ε / M) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * M ≤ ε := by
    rw [← le_div_iff₀ hM0, hδ]; exact min_le_right _ _
  filter_upwards [(Asymptotics.isLittleO_iff.mp h1) (mul_pos hq' hδ0), h0] with z hz hz0
  have hx0 := h0.self_of_nhds
  simp only [Function.comp, hz0, hx0, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs, Prod.norm_mk] at hz ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = z - x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = B z - B x := ⟨_, rfl⟩
  rw [← hu, ← hv] at hz ⊢
  have e : p * u + q * v = q * (v - u * (-p / q)) := by field_simp; ring
  rw [e, abs_mul, mul_assoc] at hz
  have h2 := le_of_mul_le_mul_left hz hq'
  have h3 : max |u| |v| ≤ |u| + |v| := max_le (by linarith [abs_nonneg v]) (by linarith [abs_nonneg u])
  have h4 : |v| ≤ |v - u * (-p / q)| + |u| * |p / q| := by
    have := abs_add_le (v - u * (-p / q)) (u * (-p / q))
    rw [sub_add_cancel, abs_mul u, neg_div, abs_neg] at this
    rwa [neg_div]
  have h5 : |v - u * (-p / q)| ≤ δ * (|u| + |v|) := h2.trans (by gcongr)
  have h6 : |v| ≤ (2 * |p / q| + 1) * |u| := by
    have : δ * (|u| + |v|) ≤ 1 / 2 * (|u| + |v|) := by gcongr
    linarith
  calc |v - u * (-p / q)| ≤ δ * (|u| + (2 * |p / q| + 1) * |u|) := h5.trans (by gcongr)
    _ = δ * M * |u| := by rw [hM]; ring
    _ ≤ ε * |u| := by gcongr

/-- **Theorem 4**: `b(c)` is differentiable with negative derivative. -/
theorem IsB.hasDerivAt (ht : IsT0 t₀) (hB : IsB t₀ B) (hc : c ∈ Ioo 0 (c1 t₀))
    (H : IsCycle c a (B c)) :
    HasDerivAt B (-(B c * (1 - A a) / (c * (A a * A (B c) - 1)))) c ∧
      -(B c * (1 - A a) / (c * (A a * A (B c) - 1))) < 0 := by
  have hc0 := hc.1
  obtain ⟨hat, htb⟩ := H.around ht
  have ha0 := H.a_pos
  have hb0 := ht.pos.trans htb
  have hb1 := H.b_lt_one
  have ha1 := hat.trans ht.lt_one
  have hA := multiplier_gt_one ha0 hat htb hb1 ht.A_eq H.h_eq
  have hAa : A a < 1 := by
    rw [← ht.A_eq]; exact A_strictMonoOn ⟨ha0, ha1⟩ ⟨ht.pos, ht.lt_one⟩ hat
  have hra := r_pos ha0 ha1
  have hrb := r_pos hb0 hb1
  have e1 := H.eq_a
  have e2 := H.eq_b
  have hpos : 0 < B c * (1 - A a) / (c * (A a * A (B c) - 1)) :=
    div_pos (mul_pos hb0 (by linarith)) (mul_pos hc0 (by linarith))
  refine ⟨?_, by linarith⟩
  have hcont : ContinuousAt B c :=
    (continuousOn_b ht hB).continuousAt (Ioo_mem_nhds hc.1 hc.2)
  have d1 : HasFDerivAt (fun z : ℝ × ℝ => F z.1 z.2)
      ((r a * (1 - A a) * r (B c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (r (B c) * (A a * A (B c) - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (c, B c) := by
    have k1 : HasFDerivAt (fun z : ℝ × ℝ => r z.2)
        ((-(r (B c) * A (B c) / B c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (c, B c) :=
      HasDerivAt.comp_hasFDerivAt (c, B c) (hasDerivAt_r hb0 hb1) hasFDerivAt_snd
    have k2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (c, B c))).mul k1
    have k3 := HasDerivAt.comp_hasFDerivAt (c, B c) (f := fun z : ℝ × ℝ => z.1 * r z.2)
      (h₂ := h) (h₂' := r a * (1 - A a)) (by simp only [e1]; exact hasDerivAt_h ha0 ha1) k2
    have k4 := HasDerivAt.comp_hasFDerivAt (c, B c) (hasDerivAt_h hb0 hb1)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (c, B c)))
    refine HasFDerivAt.congr_fderiv (k3.sub k4) ?_
    ext
    · simp
    · simp
      have hbn := hb0.ne'
      have : r a * (1 - A a) * (c * (r (B c) * A (B c) / B c)) = r (B c) * (1 - A a) * A (B c) := by
        rw [← e2]; have := hra.ne'; have := hc0.ne'; field_simp
      linarith
  have key := hasDerivAt_of_implicit (B := B) hcont (mul_pos hrb (by linarith)).ne' d1 (by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with z hz
    obtain ⟨a', H'⟩ := hB z hz
    exact H'.zero)
  refine key.congr_deriv ?_
  have h1 : A a * A (B c) - 1 ≠ 0 := by linarith
  have h2 := hrb.ne'
  rw [neg_div, neg_inj, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (1 - A a) * r (B c) * (A a * A (B c) - 1) * e2

/-- **Theorem 4**: `a(c) = φ(b(c))` is differentiable with positive derivative. -/
theorem IsB.hasDerivAt_a (ht : IsT0 t₀) (hB : IsB t₀ B) (hc : c ∈ Ioo 0 (c1 t₀)) :
    ∃ d > 0, HasDerivAt (fun c => c * r (B c)) d c := by
  obtain ⟨a, H⟩ := hB c hc
  obtain ⟨h1, h2⟩ := hB.hasDerivAt ht hc H
  have hb0 := H.a_pos.trans H.a_lt_b
  have hr := r_pos hb0 H.b_lt_one
  have hA := A_pos hb0 H.b_lt_one
  have h3 := (hasDerivAt_id c).mul ((hasDerivAt_r hb0 H.b_lt_one).comp c h1)
  refine ⟨_, ?_, h3⟩
  have h4 : 0 < r (B c) * A (B c) / B c := by positivity
  have h5 := mul_pos hc.1 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr h4) h2)
  simp only [id, one_mul, Function.comp]
  linarith

/-- **Theorem 4**: the derivative of `b(c)` is continuous. -/
theorem IsB.continuousOn_deriv (ht : IsT0 t₀) (hB : IsB t₀ B) :
    ContinuousOn (deriv B) (Ioo 0 (c1 t₀)) := by
  have cB := continuousOn_b ht hB
  have e : ∀ c ∈ Ioo 0 (c1 t₀), deriv B c =
      -(B c * (1 - A (c * r (B c))) / (c * (A (c * r (B c)) * A (B c) - 1))) := by
    intro c hc
    obtain ⟨a, H⟩ := hB c hc
    rw [(hB.hasDerivAt ht hc H).1.deriv, H.eq_a]
  refine ContinuousOn.congr ?_ e
  intro c hc
  obtain ⟨a, H⟩ := hB c hc
  have hb0 := H.a_pos.trans H.a_lt_b
  have c1' : ContinuousAt B c := cB.continuousAt (Ioo_mem_nhds hc.1 hc.2)
  have c2 : ContinuousAt (fun c => r (B c)) c := ContinuousAt.comp (g := r) (continuousAt_r hb0) c1'
  have c3 : ContinuousAt (fun c => c * r (B c)) c := continuousAt_id.mul c2
  have c4 : ContinuousAt (fun c => A (B c)) c :=
    ContinuousAt.comp (g := A) (hasDerivAt_A hb0 H.b_lt_one).continuousAt c1'
  have c5 : ContinuousAt (fun c => A (c * r (B c))) c := by
    refine ContinuousAt.comp (g := A) ?_ c3
    rw [H.eq_a]; exact (hasDerivAt_A H.a_pos (H.a_lt_b.trans H.b_lt_one)).continuousAt
  have hne : c * (A (c * r (B c)) * A (B c) - 1) ≠ 0 := by
    rw [H.eq_a]
    have := multiplier_gt_one H.a_pos (H.around ht).1 (H.around ht).2 H.b_lt_one ht.A_eq H.h_eq
    exact (mul_pos hc.1 (by linarith)).ne'
  exact ((c1'.mul (continuousAt_const.sub c5)).div
    (continuousAt_id.mul ((c5.mul c4).sub continuousAt_const)) hne).neg.continuousWithinAt

/-- **Theorem 4**: `b(c) → 1` as `c → 0`. -/
theorem tendsto_b_zero (ht : IsT0 t₀) (hB : IsB t₀ B) : Tendsto B (𝓝[>] 0) (𝓝 1) := by
  have h01 : Ioo 0 (c1 t₀) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (c1_pos ht)
  rw [tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hu ht.lt_one)
    obtain ⟨d, hd, e⟩ := hB.surj ht ((le_max_right _ _).trans_lt hy1) hy2
    filter_upwards [Ioo_mem_nhdsGT hd.1] with x hx
    have := hB.strictAntiOn ht ⟨hx.1, hx.2.trans hd.2⟩ hd hx.2
    rw [e] at this
    exact ((le_max_left _ _).trans_lt hy1).trans this
  · intro u hu
    filter_upwards [h01] with x hx
    exact (hB.mem ht hx).2.trans hu

/-- **Theorem 4**: `b(c) → t₀` as `c → c₁`. -/
theorem tendsto_b_c1 (ht : IsT0 t₀) (hB : IsB t₀ B) : Tendsto B (𝓝[<] (c1 t₀)) (𝓝 t₀) := by
  have h01 : Ioo 0 (c1 t₀) ∈ 𝓝[<] (c1 t₀) := Ioo_mem_nhdsLT (c1_pos ht)
  rw [tendsto_order]
  constructor
  · intro u hu
    filter_upwards [h01] with x hx
    exact hu.trans (hB.mem ht hx).1
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hu ht.lt_one)
    obtain ⟨d, hd, e⟩ := hB.surj ht hy1 (hy2.trans_le (min_le_right _ _))
    filter_upwards [Ioo_mem_nhdsLT hd.2] with x hx
    have := hB.strictAntiOn ht hd ⟨hd.1.trans hx.1, hx.2⟩ hx.1
    rw [e] at this
    exact this.trans (hy2.trans_le (min_le_left _ _))

/-! ### The critical orbit -/

/-- `w` is the omega constant: `w eʷ = 1`. -/
structure IsOmega (w : ℝ) : Prop where
  pos : 0 < w
  eq : w * exp w = 1

variable {w : ℝ}

/-- `κ`; the critical value is `κ c`. -/
def kap (w : ℝ) : ℝ := w * exp (-(1 / w))

def beta (w c : ℝ) : ℝ := c * exp (kap w * c) * L (kap w * c)

theorem exists_omega : ∃! w, IsOmega w := by
  have hc : Continuous fun x : ℝ => x * exp x := by fun_prop
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 : ℝ) ∈ Icc (0 * exp 0) (1 * exp 1) from ⟨by simp, by linarith [exp_one_gt_two]⟩)
  simp only at e
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (by rintro rfl; simp at e)
  refine ⟨w, ⟨hw0, e⟩, ?_⟩
  intro w' H
  have key : ∀ {x y : ℝ}, IsOmega x → IsOmega y → ¬ x < y := by
    intro x y X Y hxy
    have h1 : exp x < exp y := exp_lt_exp.mpr hxy
    have h2 : x * exp x < y * exp y := mul_lt_mul hxy h1.le (exp_pos _) Y.pos.le
    rw [X.eq, Y.eq] at h2; exact lt_irrefl _ h2
  exact le_antisymm (not_lt.mp (key ⟨hw0, e⟩ H)) (not_lt.mp (key H ⟨hw0, e⟩))

lemma IsOmega.unique {x y : ℝ} (X : IsOmega x) (Y : IsOmega y) : x = y := by
  obtain ⟨z, -, hz⟩ := exists_omega
  rw [hz x X, hz y Y]

lemma IsOmega.lt_one (W : IsOmega w) : w < 1 := by
  by_contra hcon; push Not at hcon
  have h1 : exp 1 ≤ exp w := exp_le_exp.mpr hcon
  have := W.eq
  nlinarith [exp_one_gt_two]

lemma one_lt_winv (W : IsOmega w) : 1 < 1 / w := by
  rw [lt_div_iff₀ W.pos]; linarith [W.lt_one]

lemma IsOmega.log_eq (W : IsOmega w) : log w = -w := by
  have h1 := congrArg log W.eq
  rw [log_mul W.pos.ne' (exp_pos _).ne', log_exp, log_one] at h1; linarith

lemma kap_pos (W : IsOmega w) : 0 < kap w := mul_pos W.pos (exp_pos _)

lemma L_kap (W : IsOmega w) : L (kap w) = w + 1 / w := by
  unfold L kap
  rw [log_mul W.pos.ne' (exp_pos _).ne', log_exp, W.log_eq]; ring

lemma two_le_L_kap (W : IsOmega w) : 2 ≤ L (kap w) := by
  rw [L_kap W]
  have hw := W.pos
  have : w + 1 / w - 2 = (w - 1) ^ 2 / w := by field_simp; ring
  have : 0 ≤ w + 1 / w - 2 := by rw [this]; positivity
  linarith

lemma kap_lt (W : IsOmega w) : kap w < 0.13535 := by
  have h1 : kap w = exp (-(L (kap w))) := by unfold L; rw [neg_neg, exp_log (kap_pos W)]
  have h2 : exp (-(L (kap w))) ≤ exp (-2) := exp_le_exp.mpr (by linarith [two_le_L_kap W])
  rw [h1]; exact h2.trans_lt exp_neg_two_lt

/-- The critical value. -/
lemma f_crit (W : IsOmega w) (c : ℝ) : f c (-(1 / w)) = kap w * c := by
  have hw := W.pos
  unfold f kap
  rw [abs_neg, abs_of_pos (by positivity), one_div, log_inv, W.log_eq]; ring

lemma hasDerivAt_f_ne (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (f c) (c * exp x * (log |x| + 1 / x)) x := by
  have e : f c = fun x => c * exp x * log x := by funext x; simp [f, log_abs]
  rw [e]
  refine HasDerivAt.congr_deriv
    (((hasDerivAt_exp x).const_mul c).mul (hasDerivAt_log hx)) ?_
  rw [log_abs]; ring

/-- `-1/w` is the only critical point. -/
theorem crit_iff (W : IsOmega w) (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) :
    deriv (f c) x = 0 ↔ x = -(1 / w) := by
  constructor
  · intro h
    rw [(hasDerivAt_f_ne c hx).deriv] at h
    have hp : c * exp x ≠ 0 := by have := exp_pos x; positivity
    have h1 : log |x| + 1 / x = 0 := (mul_eq_zero.mp h).resolve_left hp
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg] at h1
      have hy : 0 < -x := by linarith
      have h2 : log (-x) = 1 / (-x) := by rw [one_div_neg_eq_neg_one_div]; linarith
      have hI : IsOmega (1 / (-x)) := by
        refine ⟨by positivity, ?_⟩
        rw [← h2, exp_log hy, h2]; field_simp
      have := hI.unique W
      rw [← this]; field_simp
    · rw [abs_of_pos hpos] at h1
      have h2 := log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
      rw [one_div, log_inv, ← one_div] at h2
      linarith
  · rintro rfl
    rw [(hasDerivAt_f_ne c hx).deriv, abs_neg, abs_of_pos (one_div_pos.mpr W.pos), one_div, log_inv,
      W.log_eq, one_div, inv_neg, inv_inv]; ring

/-- On `(-∞, -1)` the map takes values in `(0, κ c]`. -/
lemma f_left (W : IsOmega w) (hc : 0 < c) {x : ℝ} (hx : x < -1) :
    0 < f c x ∧ f c x ≤ kap w * c := by
  have hw := W.pos
  set y := -x with hy
  have hy1 : 1 < y := by linarith
  have hy0 : 0 < y := by linarith
  have e : f c x = c * (exp (-y) * log y) := by
    unfold f; rw [abs_of_neg (by linarith), hy, neg_neg]; ring
  rw [e]
  refine ⟨mul_pos hc (mul_pos (exp_pos _) (log_pos hy1)), ?_⟩
  have h1 : log y ≤ w * (1 + y - 1 / w) := by
    have h2 := log_le_sub_one_of_pos (show 0 < w * y by positivity)
    rw [log_mul hw.ne' hy0.ne', W.log_eq] at h2
    have : w * (1 + y - 1 / w) = w + w * y - 1 := by field_simp
    rw [this]; linarith
  have h3 : 1 + y - 1 / w ≤ exp (y - 1 / w) := by linarith [add_one_le_exp (y - 1 / w)]
  have h4 : exp (-y) * log y ≤ kap w := by
    calc exp (-y) * log y ≤ exp (-y) * (w * exp (y - 1 / w)) := by
          gcongr; exact h1.trans (by gcongr)
      _ = kap w := by
          unfold kap
          rw [show exp (-(1 / w)) = exp (-y) * exp (y - 1 / w) by rw [← exp_add]; congr 1; ring]
          ring
  nlinarith

lemma f_kap (W : IsOmega w) (hc : 0 < c) : f c (kap w * c) = -beta w c := by
  have := kap_pos W
  unfold f beta L; rw [abs_of_pos (by positivity)]; ring

lemma f_f_crit (W : IsOmega w) (hc : 0 < c) : f c (f c (-(1 / w))) = -beta w c := by
  rw [f_crit W, f_kap W hc]

lemma beta_eq (W : IsOmega w) (c : ℝ) :
    beta w c = exp (kap w * c) * negMulLog (kap w * c) / kap w := by
  have := (kap_pos W).ne'
  unfold beta L negMulLog; field_simp

lemma continuous_beta (W : IsOmega w) : Continuous (beta w) := by
  have : beta w = fun c => exp (kap w * c) * negMulLog (kap w * c) / kap w := funext (beta_eq W)
  rw [this]
  exact ((by fun_prop : Continuous fun c : ℝ => exp (kap w * c)).mul
    (continuous_negMulLog.comp (by fun_prop))).div_const _

lemma beta_strictMono (W : IsOmega w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    beta w x < beta w y := by
  have hk := kap_pos W
  have hk2 := kap_lt W
  have hm : StrictMonoOn negMulLog (Icc 0 (exp (-1))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_negMulLog.continuousOn ?_
    intro z hz; rw [interior_Icc] at hz
    rw [deriv_negMulLog hz.1.ne']
    have := log_lt_log hz.1 hz.2
    rw [log_exp] at this; linarith
  have he : (0.2 : ℝ) < exp (-1) := by
    rw [exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]; linarith [exp_one_lt_d9]
  have hy0 : 0 < y := hx.trans_lt hxy
  have h1 : kap w * x < kap w * y := by gcongr
  have h2 : kap w * y ≤ exp (-1) := by nlinarith
  have h3 := hm ⟨by positivity, h1.le.trans h2⟩ ⟨by positivity, h2⟩ h1
  have h0 : 0 ≤ negMulLog (kap w * x) :=
    negMulLog_nonneg (by positivity) (by nlinarith)
  rw [beta_eq W, beta_eq W]
  refine div_lt_div_of_pos_right ?_ hk
  calc exp (kap w * x) * negMulLog (kap w * x) ≤ exp (kap w * y) * negMulLog (kap w * x) := by
        gcongr
    _ < exp (kap w * y) * negMulLog (kap w * y) := by gcongr

/-! ### Two numerical bounds -/

lemma t0_lt (ht : IsT0 t₀) : t₀ < 0.26 := by
  by_contra hcon; push Not at hcon
  have h1 : A 0.26 ≤ 1 := by
    rw [← ht.A_eq]
    exact A_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨ht.pos, ht.lt_one⟩ hcon
  have hL := L_pos (t := 0.26) (by norm_num) (by norm_num)
  have h2 : L 0.26 < 1.3513 := by
    unfold L
    have h3 : (1 / 0.26 : ℝ) < exp 1.3513 := by
      refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (x := 1.3513) (by norm_num) 9)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h4 := log_lt_log (by norm_num) h3
    rw [log_exp, one_div, log_inv] at h4; exact h4
  have h5 : 1 / L 0.26 ≤ 0.74 := by unfold A at h1; linarith
  rw [div_le_iff₀ hL] at h5
  linarith

lemma c1_lt (ht : IsT0 t₀) : c1 t₀ < 1 / 4 := by
  have h1 := t0_lt ht
  have h0 := ht.pos
  have h2 : exp t₀ < 1.2987 := by
    have e1 : exp t₀ ≤ exp 0.26 := exp_le_exp.mpr h1.le
    have e2 : exp (0.26 : ℝ) = exp 0.01 ^ 26 := by rw [← exp_natCast_mul]; norm_num
    have e3 : exp (0.01 : ℝ) ≤ 1 / (1 - 0.01) :=
      exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have e4 : exp (0.01 : ℝ) ^ 26 ≤ (1 / (1 - 0.01)) ^ 26 := pow_le_pow_left₀ (exp_pos _).le e3 26
    have e5 : (1 / (1 - 0.01) : ℝ) ^ 26 < 1.2987 := by norm_num
    linarith
  have h3 : t₀ * (1 - t₀) ≤ 0.1924 := by nlinarith
  have h4 : 0 < t₀ * (1 - t₀) := mul_pos h0 (by linarith)
  unfold c1
  nlinarith [exp_pos t₀]

lemma omega_gt (W : IsOmega w) : 0.56 < w := by
  by_contra hcon; push Not at hcon
  have e1 : exp w ≤ exp 0.56 := exp_le_exp.mpr hcon
  have e2 : exp (0.56 : ℝ) = exp 0.056 ^ 10 := by rw [← exp_natCast_mul]; norm_num
  have e3 : exp (0.056 : ℝ) ≤ 1 / (1 - 0.056) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have e4 : exp (0.056 : ℝ) ^ 10 ≤ (1 / (1 - 0.056)) ^ 10 := pow_le_pow_left₀ (exp_pos _).le e3 10
  have e5 : (1 / (1 - 0.056) : ℝ) ^ 10 < 1.78 := by norm_num
  have := W.eq
  have := W.pos
  have h6 : exp w < 1.78 := by linarith
  nlinarith [exp_pos w]

lemma beta_lt_one (W : IsOmega w) (hc : 0 < c) (hc4 : c < 1 / 4) : beta w c < 1 := by
  have hk := kap_pos W
  have hk2 := kap_lt W
  have hw := W.pos
  have hw2 := omega_gt W
  have hw1 := W.lt_one
  have h1 : L (kap w * c) = w + 1 / w + L c := by
    rw [← L_kap W]; unfold L; rw [log_mul hk.ne' hc.ne']; ring
  have h2 : w + 1 / w ≤ 2.346 := by
    have : (2.346 : ℝ) - (w + 1 / w) = (2.346 * w - w ^ 2 - 1) / w := by field_simp; ring
    have h3 : 0 ≤ (2.346 * w - w ^ 2 - 1) / w := div_nonneg (by nlinarith) hw.le
    linarith
  have h3 : c * L c ≤ 0.36788 := by
    have e1 := exp_one_gt_d9
    have h4 := log_le_sub_one_of_pos (show 0 < 1 / (c * exp 1) by positivity)
    rw [one_div, log_inv, log_mul hc.ne' (exp_pos _).ne', log_exp] at h4
    have h5 : L c ≤ (c * exp 1)⁻¹ := by unfold L; linarith
    have h6 : c * L c ≤ (exp 1)⁻¹ := by
      calc c * L c ≤ c * (c * exp 1)⁻¹ := by gcongr
        _ = (exp 1)⁻¹ := by field_simp
    refine h6.trans ?_
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num; linarith
  have h7 : exp (kap w * c) ≤ 1.0351 := by
    have hkc : kap w * c ≤ 0.0339 := by nlinarith
    have : exp (0.0339 : ℝ) ≤ 1 / (1 - 0.0339) :=
      exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h8 : (1 / (1 - 0.0339) : ℝ) ≤ 1.0351 := by norm_num
    exact (exp_le_exp.mpr hkc).trans (this.trans h8)
  have h9 : c * (w + 1 / w + L c) ≤ 0.95438 := by nlinarith
  have h10 : 0 < exp (kap w * c) := exp_pos _
  unfold beta; rw [h1]
  calc c * exp (kap w * c) * (w + 1 / w + L c) = exp (kap w * c) * (c * (w + 1 / w + L c)) := by ring
    _ ≤ exp (kap w * c) * 0.95438 := by gcongr
    _ ≤ 1.0351 * 0.95438 := by gcongr
    _ < 1 := by norm_num

lemma t0_lt_beta_c1 (W : IsOmega w) (ht : IsT0 t₀) : t₀ < beta w (c1 t₀) := by
  have hk := kap_pos W
  have hc := c1_pos ht
  have hc4 := c1_lt ht
  have h0 := ht.pos
  have h1 : 2 ≤ L (kap w * c1 t₀) := by
    have : L (kap w * c1 t₀) = L (kap w) + L (c1 t₀) := by
      unfold L; rw [log_mul hk.ne' hc.ne']; ring
    rw [this]; linarith [two_le_L_kap W, L_pos hc (by linarith : c1 t₀ < 1)]
  have h2 : 1 ≤ exp (kap w * c1 t₀) := one_le_exp (by positivity)
  have h3 : 0.74 * t₀ ≤ c1 t₀ := by
    have h4 : 1 ≤ exp t₀ := one_le_exp h0.le
    have h5 := t0_lt ht
    have h6 : 0 < t₀ * (1 - t₀) := mul_pos h0 (by linarith)
    unfold c1; nlinarith
  unfold beta
  calc t₀ < c1 t₀ * 1 * 2 := by linarith
    _ ≤ c1 t₀ * exp (kap w * c1 t₀) * L (kap w * c1 t₀) := by gcongr

/-! ### The crisis (Theorem 6) -/

/-- `c` is a crisis parameter: the critical orbit lands on the 2-cycle after two steps. -/
def IsCrisis (w c : ℝ) : Prop := ∃ a b, IsCycle c a b ∧ f c (f c (-(1 / w))) = -b

lemma IsCrisis.cycle_eq (W : IsOmega w) (ht : IsT0 t₀) (hc : 0 < c) (C : IsCrisis w c)
    (H : IsCycle c a b) : beta w c = b := by
  obtain ⟨a', b', H', e⟩ := C
  rw [f_f_crit W hc] at e
  rw [(H.unique ht hc H').2]; linarith

/-- **Theorem 6**: there is exactly one crisis parameter in `(0, c₁)`. -/
theorem existsUnique_crisis (W : IsOmega w) (ht : IsT0 t₀) :
    ∃! c, c ∈ Ioo 0 (c1 t₀) ∧ IsCrisis w c := by
  have hc1 := c1_pos ht
  have hc4 := c1_lt ht
  have hb0 : beta w 0 = 0 := by simp [beta]
  obtain ⟨c0, hc0, e0⟩ := intermediate_value_Icc hc1.le (continuous_beta W).continuousOn
    (show t₀ ∈ Icc (beta w 0) (beta w (c1 t₀)) from
      ⟨by rw [hb0]; exact ht.pos.le, (t0_lt_beta_c1 W ht).le⟩)
  have h0 : 0 < c0 := lt_of_le_of_ne hc0.1 (by
    rintro rfl; rw [hb0] at e0; linarith [ht.pos])
  have h01 : c0 < c1 t₀ := lt_of_le_of_ne hc0.2 (by
    rintro rfl; linarith [t0_lt_beta_c1 W ht])
  have hbeta : ∀ c ∈ Icc c0 (c1 t₀), t₀ ≤ beta w c := by
    intro c hc
    rcases hc.1.lt_or_eq with h | h
    · rw [← e0]; exact (beta_strictMono W h0.le h (by linarith [hc.2])).le
    · rw [← h, e0]
  have hcont : ContinuousOn (fun c => F c (beta w c)) (Icc c0 (c1 t₀)) := by
    intro c hc
    have hp := ht.pos.trans_le (hbeta c hc)
    have cb := (continuous_beta W).continuousAt (x := c)
    have c2 : ContinuousAt (fun c => r (beta w c)) c :=
      ContinuousAt.comp (g := r) (continuousAt_r hp) cb
    have c3 : ContinuousAt (fun c => h (c * r (beta w c))) c :=
      ContinuousAt.comp (g := h) continuous_h.continuousAt (continuousAt_id.mul c2)
    exact (c3.sub (continuous_h.continuousAt.comp cb)).continuousWithinAt
  have hL : F c0 (beta w c0) < 0 := by rw [e0]; exact F_t0_neg ht h0 h01
  have hR : 0 < F (c1 t₀) (beta w (c1 t₀)) :=
    F_c1_pos ht (t0_lt_beta_c1 W ht) (beta_lt_one W hc1 hc4)
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc h01.le hcont ⟨hL.le, hR.le⟩
  simp only at hFc
  have hlt : c0 < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hgt : c < c1 t₀ := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  have hcp := h0.trans hlt
  have hbt : t₀ < beta w c := by rw [← e0]; exact beta_strictMono W h0.le hlt (by linarith)
  have hb1 : beta w c < 1 := beta_lt_one W hcp (by linarith)
  refine ⟨c, ⟨⟨hcp, hgt⟩, _, beta w c,
    isCycle_of_zero ht hcp hbt hb1 (mul_r_lt ht hcp hgt.le hbt hb1) hFc, f_f_crit W hcp⟩, ?_⟩
  -- uniqueness
  have key : ∀ {x y : ℝ}, x ∈ Ioo 0 (c1 t₀) → y ∈ Ioo 0 (c1 t₀) → IsCrisis w x → IsCrisis w y →
      ¬ x < y := by
    intro x y hx hy Cx Cy hxy
    obtain ⟨a, b, H⟩ := exists_cycle ht hx.1 hx.2
    obtain ⟨a', b', H'⟩ := exists_cycle ht hy.1 hy.2
    have e1 := Cx.cycle_eq W ht hx.1 H
    have e2 := Cy.cycle_eq W ht hy.1 H'
    have h1 := H.anti ht hx.1 hxy H'
    have h2 := beta_strictMono W hx.1.le hxy (by linarith [hy.2])
    linarith
  have C : IsCrisis w c := ⟨_, beta w c,
    isCycle_of_zero ht hcp hbt hb1 (mul_r_lt ht hcp hgt.le hbt hb1) hFc, f_f_crit W hcp⟩
  rintro c' ⟨hc', C'⟩
  exact le_antisymm (not_lt.mp (key ⟨hcp, hgt⟩ hc' C C')) (not_lt.mp (key hc' ⟨hcp, hgt⟩ C' C))

lemma beta_lt_b (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : cs < c1 t₀) (C : IsCrisis w cs)
    (hc : 0 < c) (hlt : c < cs) (H : IsCycle c a b) : beta w c < b := by
  obtain ⟨a', b', H'⟩ := exists_cycle ht (hc.trans hlt) hcs
  have h1 := C.cycle_eq W ht (hc.trans hlt) H'
  have h2 := H.anti ht hc hlt H'
  have h3 := beta_strictMono W hc.le hlt (by linarith [c1_lt ht])
  linarith

lemma b_le_beta (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) : b ≤ beta w c := by
  rcases hle.lt_or_eq with h | h
  · obtain ⟨a', b', H'⟩ := exists_cycle ht hcs (h.trans hc1)
    have h1 := C.cycle_eq W ht hcs H'
    have h2 := H'.anti ht hcs h H
    have h3 := beta_strictMono W hcs.le h (by linarith [c1_lt ht])
    linarith
  · subst h; exact (C.cycle_eq W ht hcs H).ge

/-- `β(c) > a(c)`, so for `c < c*` the point `f²(x*) = -β(c)` lies in the basin `(-b, -a)`. -/
lemma a_lt_beta (W : IsOmega w) (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀)
    (H : IsCycle c a b) : a < beta w c := by
  have hk := kap_pos W
  have hk2 := kap_lt W
  have hc4 := c1_lt ht
  have hv : 0 < kap w * c := by positivity
  have hv1 : kap w * c ≤ 0.0339 := by nlinarith
  have hLv : 2 ≤ L (kap w * c) := by
    have e : L (kap w * c) = L (kap w) + L c := by
      unfold L; rw [log_mul hk.ne' hc.ne']; ring
    linarith [two_le_L_kap W, L_pos hc (by linarith)]
  have hvt : kap w * c < t₀ := by
    by_contra hcon
    have h1 := A_strictMonoOn.monotoneOn ⟨ht.pos, ht.lt_one⟩ ⟨hv, by linarith⟩ (not_lt.mp hcon)
    rw [ht.A_eq] at h1
    have h2 : 1 / L (kap w * c) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hLv
    unfold A at h1; linarith
  have hvb := hvt.trans (H.around ht).2
  have h4 : L b < L (kap w * c) := by unfold L; linarith [log_lt_log hv hvb]
  have hLb := L_pos (hv.trans hvb) H.b_lt_one
  have h5 : 1 ≤ exp (kap w * c) := one_le_exp hv.le
  have h6 : exp (-b) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  calc a = c * (exp (-b) * L b) := H.eq_a.symm
    _ ≤ c * (1 * L b) := by gcongr
    _ < c * (1 * L (kap w * c)) := by gcongr
    _ ≤ c * (exp (kap w * c) * L (kap w * c)) := by gcongr
    _ = beta w c := by unfold beta; ring

/-- The set `K` of the paper. -/
def K (w c a b : ℝ) : Set ℝ := Iic (-b) ∪ Ico (-a) 0 ∪ Ioc 0 (kap w * c)

lemma exp_mul_L_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    exp y * L y ≤ exp x * L x := by
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z => exp z * L z)
      (exp z * L z + exp z * -(1 / z)) z := fun z hz =>
    (hasDerivAt_exp z).mul (hasDerivAt_L hz.1)
  have : StrictAntiOn (fun z => exp z * L z) (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (continuousOn_of_hasDerivAt hd) ?_
    intro z hz; rw [interior_Ioo] at hz
    rw [(hd z hz).deriv]
    have h1 := log_le_sub_one_of_pos (show 0 < 1 / z from one_div_pos.mpr hz.1)
    rw [one_div, log_inv, ← one_div] at h1
    have : L z - 1 / z < 0 := by unfold L; linarith
    have h2 := exp_pos z
    nlinarith
  exact this.antitoneOn ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy

/-- **Theorem 6 (1)**: for `c* ≤ c < c₁` the set `K` is forward invariant. (In Lean `f c 0 = 0`,
so orbits that hit the singularity are recorded by the value `0`.) -/
theorem K_invariant (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) {x : ℝ} (hx : x ∈ K w c a b) :
    f c x ∈ K w c a b ∨ f c x = 0 := by
  have hc := hcs.trans_le hle
  have hk := kap_pos W
  have hk2 := kap_lt W
  have hc4 := c1_lt ht
  have hb0 := H.a_pos.trans H.a_lt_b
  have hbeta := b_le_beta W ht hcs C hle hc1 H
  rcases hx with (hx | hx) | hx
  · rcases lt_trichotomy x (-1) with h | h | h
    · left; right; exact f_left W hc h
    · right; rw [h]; simp [f]
    · left; left; right
      have hx' : b ≤ -x := by linarith [mem_Iic.mp hx]
      have e : f c x = -(c * r (-x)) := by have := f_neg c (-x); rwa [neg_neg] at this
      have h1 := r_pos (hb0.trans_le hx') (by linarith : -x < 1)
      have h2 : c * r (-x) ≤ a := by
        rw [← H.eq_a]
        rcases hx'.lt_or_eq with h' | h'
        · exact (mul_lt_mul_of_pos_left (r_strictAnti hb0 h' (by linarith)) hc).le
        · rw [h']
      have h3 : 0 < c * r (-x) := by positivity
      rw [e]; exact ⟨by linarith, by linarith⟩
  · left; left; left
    have hx1 : -x ≤ a := by linarith [hx.1]
    have hx0 : 0 < -x := by linarith [hx.2]
    have e : f c x = -(c * r (-x)) := by have := f_neg c (-x); rwa [neg_neg] at this
    have h2 : b ≤ c * r (-x) := by
      rw [← H.eq_b]
      rcases hx1.lt_or_eq with h' | h'
      · exact (mul_lt_mul_of_pos_left (r_strictAnti hx0 h' (H.a_lt_b.trans H.b_lt_one)) hc).le
      · rw [h']
    rw [e, mem_Iic]; linarith
  · left; left; left
    have h1 := exp_mul_L_anti hx.1 hx.2 (by nlinarith : kap w * c < 1)
    have e : f c x = -(c * (exp x * L x)) := by
      unfold f L; rw [abs_of_pos hx.1]; ring
    have h2 : beta w c ≤ c * (exp x * L x) := by
      unfold beta; rw [mul_assoc]; gcongr
    rw [e, mem_Iic]; linarith

/-- **Theorem 6 (1)**: no orbit starting in `K` converges to the fixed point. -/
theorem K_not_tendsto (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) {s : ℝ} (S : IsFixed c s)
    {x : ℝ} (hx : x ∈ K w c a b) :
    ¬ Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) := by
  intro hT
  have hc := hcs.trans_le hle
  have hk := kap_pos W
  have orb : ∀ n, (f c)^[n] x ∈ K w c a b ∨ (f c)^[n] x = 0 := by
    intro n
    induction n with
    | zero => exact Or.inl hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact K_invariant W ht hcs C hle hc1 H h
      · right; rw [h]; simp [f]
  have hs := S.between hc H
  have ha := H.a_pos
  obtain ⟨n, hn⟩ := (hT.eventually
    (Ioo_mem_nhds (by linarith [hs.2] : -b < -s) (by linarith [hs.1] : -s < -a))).exists
  rcases orb n with (((h | h) | h) | h)
  · linarith [hn.1, mem_Iic.mp h]
  · linarith [hn.2, h.1]
  · linarith [hn.2, h.1]
  · rw [h] at hn; linarith [hn.2]

/-- **Theorem 6 (2)**: for `c < c*` the critical orbit converges to the fixed point. -/
theorem crit_tendsto (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : cs < c1 t₀)
    (C : IsCrisis w cs) (hc : 0 < c) (hlt : c < cs) {s : ℝ} (S : IsFixed c s) :
    Tendsto (fun n => (f c)^[n] (-(1 / w))) atTop (𝓝 (-s)) := by
  have hc1 := hlt.trans hcs
  obtain ⟨a, b, H⟩ := exists_cycle ht hc hc1
  have key := tendsto_fixed_all ht hc hc1 S H (x := -beta w c)
    ⟨by linarith [beta_lt_b W ht hcs C hc hlt H], by linarith [a_lt_beta W ht hc hc1 H]⟩
  rw [← tendsto_add_atTop_iff_nat 2]
  refine key.congr fun n => ?_
  rw [Function.iterate_add_apply, ← f_f_crit W hc]; rfl

/-! ### Existence of `t₀` -/

theorem exists_t0 : ∃! t₀, IsT0 t₀ := by
  have hd : ContinuousOn A (Icc 0.1 0.5) := fun x hx =>
    (hasDerivAt_A (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have h1 : A 0.1 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ L 0.1 := by
      unfold L
      have : (0.1 : ℝ) ≤ exp (-2) := by
        have e : exp (-2 : ℝ) = 1 / (exp 1 * exp 1) := by
          rw [← exp_add, exp_neg, one_div]; norm_num
        rw [e, le_div_iff₀ (by positivity)]
        nlinarith [exp_one_lt_d9, exp_pos 1]
      have := log_le_log (by norm_num) this
      rw [log_exp] at this; linarith
    have : 1 / L 0.1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    unfold A; linarith
  have h2 : 1 ≤ A 0.5 := by
    have h3 : L 0.5 ≤ 1 := by
      unfold L
      have e : (0.5 : ℝ) = 2⁻¹ := by norm_num
      rw [e, log_inv]; linarith [log_two_lt_d9]
    have h4 := L_pos (t := 0.5) (by norm_num) (by norm_num)
    have : 1 ≤ 1 / L 0.5 := by rw [le_div_iff₀ h4]; linarith
    unfold A; linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) hd ⟨h1, h2⟩
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2], e⟩, ?_⟩
  intro t' H
  exact A_strictMonoOn.injOn ⟨H.pos, H.lt_one⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by rw [H.A_eq, e])

end

end Crisis
