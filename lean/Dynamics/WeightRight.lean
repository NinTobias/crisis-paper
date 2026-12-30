module

public import Dynamics.Families

/-!
# Uniform regularity of the weight for `t > 1`
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- The weight `1/|S'|` for `t > 1`. -/
def gR (w c b t : ℝ) : ℝ :=
  √(tau w c t * (tau w c t - b)) / (√(t * (t - b)) * ((1 / Lam w c t - uu c t) * |rr t|))

/-- `(τ - b)/D`. -/
def RR (w c b t : ℝ) : ℝ := (tau w c t - b) / Dt w t

lemma Lam_eq (W : IsOmega w) (hc : 0 < c) (t : ℝ) : Lam w c t = L c + Mt t := by
  unfold Lam; rw [L_mul (kap_pos W) hc, L_kap W, Mt_eq w]; ring

lemma uu_eq' (ht : 1 < t) : uu c t = c * exp (-Mt t) := by
  unfold uu Mt
  rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (log_pos ht)]; ring

/-! ### Regularity of the parameter-free functions -/

section base

variable {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ}

/-- The two sides of the critical point. -/
def Side (w : ℝ) (A : Set ℝ) : Prop := A = Ioo 1 (1 / w) ∨ A = Ioi (1 / w)

lemma Side.sub (W : IsOmega w) {A : Set ℝ} (hA : Side w A) : ∀ t ∈ A, 1 < t := by
  rcases hA with rfl | rfl
  · exact fun t ht => ht.1
  · exact fun t ht => (one_lt_winv W).trans ht

lemma Side.shape (W : IsOmega w) {A : Set ℝ} (hA : Side w A) :
    ∃ p, 0 < p ∧ (A = Ioi p ∨ ∃ q > p, A = Ioo p q) := by
  rcases hA with rfl | rfl
  · exact ⟨1, one_pos, Or.inr ⟨_, one_lt_winv W, rfl⟩⟩
  · exact ⟨_, one_div_pos.mpr W.pos, Or.inl rfl⟩

lemma Mt_mono (W : IsOmega w) : MonotoneOn Mt (Ioi (1 / w)) := fun x hx y hy hxy => by
  rw [Mt_eq w, Mt_eq w]
  linarith [Dt_mono W (mem_Ici.mpr (le_of_lt hx)) (mem_Ici.mpr (le_of_lt hy)) hxy]

lemma Mt_anti (W : IsOmega w) : AntitoneOn Mt (Ioo 1 (1 / w)) := fun x hx y hy hxy => by
  rw [Mt_eq w, Mt_eq w]
  linarith [Dt_anti W ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy]

/-- A bounded decreasing function of `M` is regular. -/
lemma reg_of_M (W : IsOmega w) (he : Ctl e D) {A : Set ℝ} (hA : Side w A) (hD : ∀ i, D i ⊆ A)
    {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ici 2.33)) (hm : AntitoneOn Φ (Ici 2.33))
    (hb : ∀ x ∈ Ici (2.33 : ℝ), |Φ x| ≤ 1) : Reg e D fun _ t => Φ (Mt t) := by
  have h1 := hA.sub W
  have h2 : ∀ t ∈ A, Mt t ∈ Ici (2.33 : ℝ) := fun t ht => Mt_ge W (h1 t ht)
  obtain ⟨p, hp, hA'⟩ := hA.shape W
  refine Reg.base he hp hA' (hΦ.comp (fun t ht =>
    (hasDerivAt_Mt (h1 t ht)).continuousAt.continuousWithinAt) h2) ?_ (fun t ht => hb _ (h2 t ht)) hD
  rcases hA with rfl | rfl
  · exact Or.inl fun x hx y hy hxy => hm (h2 y hy) (h2 x hx) (Mt_anti W hx hy hxy)
  · exact Or.inr fun x hx y hy hxy => hm (h2 x hx) (h2 y hy) (Mt_mono W hx hy hxy)

lemma reg_m (W : IsOmega w) (he : Ctl e D) {A : Set ℝ} (hA : Side w A) (hD : ∀ i, D i ⊆ A) :
    Reg e D fun _ t => (Mt t)⁻¹ := by
  refine reg_of_M W he hA hD (Φ := fun x => x⁻¹) ?_ ?_ ?_
  · exact continuousOn_inv₀.mono fun x hx => by
      have : (2.33 : ℝ) ≤ x := hx
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
  · intro x hx y _ hxy
    have : (2.33 : ℝ) ≤ x := hx
    exact inv_anti₀ (by linarith) hxy
  · intro x hx
    have : (2.33 : ℝ) ≤ x := hx
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

lemma reg_E1 (W : IsOmega w) (he : Ctl e D) {A : Set ℝ} (hA : Side w A) (hD : ∀ i, D i ⊆ A) :
    Reg e D fun _ t => exp (-Mt t) := by
  refine reg_of_M W he hA hD (Φ := fun x => exp (-x)) (by fun_prop) ?_ ?_
  · exact fun x _ y _ hxy => exp_le_exp.mpr (by linarith)
  · intro x hx
    have : (2.33 : ℝ) ≤ x := hx
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]; linarith

lemma reg_E2 (W : IsOmega w) (he : Ctl e D) {A : Set ℝ} (hA : Side w A) (hD : ∀ i, D i ⊆ A) :
    Reg e D fun _ t => Mt t * exp (-Mt t) := by
  refine reg_of_M W he hA hD (Φ := fun x => x * exp (-x)) (by fun_prop) ?_ ?_
  · intro x hx y _ hxy
    have hx' : (2.33 : ℝ) ≤ x := hx
    have h1 : y ≤ x * exp (y - x) := by
      have := add_one_le_exp (y - x)
      nlinarith
    calc y * exp (-y) ≤ x * exp (y - x) * exp (-y) := by gcongr
      _ = x * exp (-x) := by rw [mul_assoc, ← exp_add]; ring_nf
  · intro x hx
    have : (2.33 : ℝ) ≤ x := hx
    rw [abs_of_nonneg (by positivity), exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp x]

lemma reg_z (he : Ctl e D) {p : ℝ} (hp : 0 < p) (hD : ∀ i, D i ⊆ Ioi p) :
    Reg e D fun _ t => 1 / t := by
  refine Reg.base he hp (Or.inl rfl) (M := 1 / p) ?_ (Or.inr ?_) ?_ hD
  · exact continuousOn_const.div continuousOn_id fun x hx => (hp.trans hx).ne'
  · exact fun x hx y _ hxy => one_div_le_one_div_of_le (hp.trans hx) hxy
  · intro x hx
    have := hp.trans hx
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hp (le_of_lt hx)

end base

/-! ### The regular factor `ω` -/

lemma exists_bm (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (hcm : cm ∈ Ioc 0 cs) :
    ∃ bm < 1, ∀ i : Idx w t₀ cs cm, i.b ≤ bm := by
  obtain ⟨a', b', H'⟩ := exists_cycle T0 hcm.1 (hcm.2.trans_lt hcs.2)
  refine ⟨b', H'.b_lt_one, fun i => ?_⟩
  rcases i.le.lt_or_eq with h | h
  · exact (H'.anti T0 hcm.1 h i.sub.H).le
  · have H := i.sub.H
    rw [← h] at H
    exact (H.unique T0 hcm.1 H').2.le

namespace Idx

variable (i : Idx w t₀ cs cm)

lemma c_lt_one : i.c < 1 := by linarith [i.sub.hle, i.sub.num.hi]

lemma Lc (hcm : 0 < cm) : 0 ≤ L i.c ∧ |L i.c| ≤ L cm := by
  have h0 : 0 ≤ L i.c := by
    unfold L; linarith [log_nonpos i.sub.hc.le i.c_lt_one.le]
  refine ⟨h0, ?_⟩
  rw [abs_of_nonneg h0]
  exact neg_le_neg (log_le_log hcm i.le)

lemma c_abs : |i.c| ≤ 1 := by rw [abs_of_pos i.sub.hc]; exact i.c_lt_one.le

lemma b_abs : |i.b| ≤ 1 := by rw [abs_of_pos i.b_pos]; exact i.sub.H.b_lt_one.le

lemma uL (ht : 1 < t) : uu i.c t * Lam w i.c t ≤ 0.1 := by
  have h1 := (i.sub.worst (Dt_nonneg i.sub.W ht)).1
  have h2 := exp_neg_mul_le (show 1 ≤ L (kap w * i.c) by linarith [i.sub.lam0.1])
    (Dt_nonneg i.sub.W ht)
  have h3 := mul_pos (kap_pos i.sub.W) i.sub.hc
  rw [uu_eq i.sub.W ht]
  unfold Lam
  calc kap w * i.c * exp (-Dt w t) * (L (kap w * i.c) + Dt w t)
      = kap w * i.c * (exp (-Dt w t) * (L (kap w * i.c) + Dt w t)) := by ring
    _ ≤ kap w * i.c * L (kap w * i.c) := by gcongr
    _ ≤ 0.1 := by linarith

lemma uu_pos (ht : 1 < t) : 0 < uu i.c t :=
  mul_pos (mul_pos i.sub.hc (exp_pos _)) (log_pos ht)

lemma Lam_ge (ht : 1 < t) : 3.9 ≤ Lam w i.c t := by
  unfold Lam; linarith [Dt_nonneg i.sub.W ht, i.sub.lam0.1]

lemma tau_pos (ht : 1 < t) : 0 < tau w i.c t := by
  unfold tau; have := i.sub.hc; have := i.Lam_ge ht; positivity

end Idx

/-- `ω`-factor with a parameter-free function `B2` and a power `Y` that is `1` or `Λ/M` or `Λ`. -/
def Om (c b : ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  √(c * exp (uu c t) * Y t ^ 3 / (1 - b * (1 / t)))

section regs

variable {D : Idx w t₀ cs cm → Set ℝ}

lemma reg_uu (W : IsOmega w) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A) (hD : ∀ i, D i ⊆ A) :
    Reg ee D fun i t => uu i.c t :=
  ((reg_E1 W he hA hD).cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1) fun i => i.c_abs).congr
    fun i t ht => uu_eq' (hA.sub W t (hD i ht))

lemma reg_uL (W : IsOmega w) (hcm : 0 < cm) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A)
    (hD : ∀ i, D i ⊆ A) : Reg ee D fun i t => uu i.c t * Lam w i.c t := by
  have h1 := (reg_E1 W he hA hD).cmul (a := fun i : Idx w t₀ cs cm => L i.c) (M := L cm)
    fun i => (i.Lc hcm).2
  refine ((h1.add (reg_E2 W he hA hD)).cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1)
    fun i => i.c_abs).congr fun i t ht => ?_
  rw [uu_eq' (hA.sub W t (hD i ht)), Lam_eq W i.sub.hc]; ring

lemma reg_Om (W : IsOmega w) {bm : ℝ} (hcm : 0 < cm) (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A)
    (hD : ∀ i, D i ⊆ A) {Y : Idx w t₀ cs cm → ℝ → ℝ} (hY : Reg ee D Y)
    (hY1 : ∀ i, ∀ t ∈ D i, 1 ≤ Y i t) : Reg ee D fun i t => Om i.c i.b (Y i) t := by
  have h1 : ∀ i, ∀ t ∈ D i, 1 < t := fun i t ht => hA.sub W t (hD i ht)
  have e1 := (reg_uu W he hA hD).exp
  have e2 := ((hY.mul hY).mul hY).congr (F' := fun i t => Y i t ^ 3) fun i t _ => by ring
  have e3 : Reg ee D fun i t => 1 - i.b * (1 / t) :=
    (Reg.const (a := fun _ => 1) (M := 1) (by simp)).sub
      ((reg_z he one_pos fun i t ht => h1 i t ht).cmul (a := fun i : Idx w t₀ cs cm => i.b)
        (M := 1) fun i => i.b_abs)
  have lo : ∀ i, ∀ t ∈ D i, 1 - bm ≤ 1 - i.b * (1 / t) := fun i t ht => by
    have : i.b * (1 / t) ≤ i.b * 1 := by
      have := i.b_pos
      gcongr
      rw [div_le_one (by linarith [h1 i t ht])]; exact (h1 i t ht).le
    linarith [hb i]
  have e4 := ((e1.cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1) fun i => i.c_abs).mul e2).div
    e3 (by linarith : 0 < 1 - bm) lo
  refine e4.sqrt hcm fun i t ht => ?_
  have ht1 := h1 i t ht
  have b0 := i.b_pos
  have b1 : 1 - i.b * (1 / t) ≤ 1 := by
    have : 0 ≤ i.b * (1 / t) := by positivity
    linarith
  have b2 : 0 < 1 - i.b * (1 / t) := by linarith [lo i t ht]
  rw [le_div_iff₀ b2]
  have hc := i.sub.hc
  have b3 : 1 ≤ exp (uu i.c t) := one_le_exp (i.uu_pos ht1).le
  have b4 : 1 ≤ Y i t ^ 3 := one_le_pow₀ (hY1 i t ht)
  calc cm * (1 - i.b * (1 / t)) ≤ i.c * 1 := mul_le_mul i.le b1 b2.le hc.le
    _ ≤ i.c * exp (uu i.c t) * Y i t ^ 3 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le b3 b4) hc.le

lemma reg_q (W : IsOmega w) (hcm : 0 < cm) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A)
    (hD : ∀ i, D i ⊆ A) : Reg ee D fun i t => (1 - uu i.c t * Lam w i.c t)⁻¹ :=
  ((Reg.const (a := fun _ => 1) (M := 1) (by simp)).sub (reg_uL W hcm he hA hD)).inv
    (δ := 0.9) (by norm_num) fun i t ht => by
      linarith [i.uL (hA.sub W t (hD i ht))]

end regs

/-- The algebra behind the factorisation of the weight. -/
lemma gR_factor (i : Idx w t₀ cs cm) (h1 : 1 < t) (h2 : t ≠ 1 / w) (hb : i.b ≤ tau w i.c t)
    {B Y : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hY : 0 ≤ Y t) (hB : 0 ≤ B t)
    (h : B t * Y t ^ 3 * k ^ 2 = Lam w i.c t ^ 3 * Dt w t / (t ^ 2 * rr t ^ 2)) :
    gR w i.c i.b t = √(RR w i.c i.b t) *
      (√(B t) * (Om i.c i.b Y t * k * (1 - uu i.c t * Lam w i.c t)⁻¹)) := by
  have W := i.sub.W
  have hD := Dt_pos W h1 h2
  have hL := i.Lam_ge h1
  have hu := i.uL h1
  have hb0 := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hτ := i.tau_pos h1
  have hr : rr t ≠ 0 := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (rr_neg W h1 h).ne
    · exact (rr_pos W h).ne'
  have hbt : 0 < t - i.b := by linarith
  have hz : 0 < 1 - i.b * (1 / t) := by
    have : i.b * (1 / t) < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
    linarith
  have hq : 1 / Lam w i.c t - uu i.c t = (1 - uu i.c t * Lam w i.c t) / Lam w i.c t := by
    field_simp
  have hq0 : 0 < 1 - uu i.c t * Lam w i.c t := by linarith
  have hRR : 0 ≤ RR w i.c i.b t := div_nonneg (by linarith) hD.le
  have hc := i.sub.hc
  have hO : 0 ≤ i.c * exp (uu i.c t) * Y t ^ 3 / (1 - i.b * (1 / t)) := by positivity
  have ha := abs_pos.mpr hr
  have ht0 : 0 < t := by linarith
  have lhs0 : 0 ≤ gR w i.c i.b t := by
    unfold gR; rw [hq]; positivity
  have rhs0 : 0 ≤ √(RR w i.c i.b t) *
      (√(B t) * (Om i.c i.b Y t * k * (1 - uu i.c t * Lam w i.c t)⁻¹)) := by
    unfold Om; positivity
  rw [← sq_eq_sq₀ lhs0 rhs0]
  unfold gR Om
  rw [hq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    sq_sqrt (mul_nonneg hτ.le (by linarith)), sq_sqrt (by positivity), sq_sqrt hRR, sq_sqrt hB,
    sq_sqrt hO, sq_abs]
  have e1 : tau w i.c t = i.c * exp (uu i.c t) * Lam w i.c t := rfl
  have e2 : RR w i.c i.b t = (tau w i.c t - i.b) / Dt w t := rfl
  have e3 : RR w i.c i.b t * (B t * (i.c * exp (uu i.c t) * Y t ^ 3 / (1 - i.b * (1 / t)) * k ^ 2 *
      (1 - uu i.c t * Lam w i.c t)⁻¹ ^ 2)) = RR w i.c i.b t * (B t * Y t ^ 3 * k ^ 2) *
      (i.c * exp (uu i.c t)) / ((1 - i.b * (1 / t)) * (1 - uu i.c t * Lam w i.c t) ^ 2) := by
    field_simp
  rw [e3, h, e2]
  have hz' : t - i.b ≠ 0 := hbt.ne'
  have e4 : 1 - i.b * (1 / t) = (t - i.b) / t := by field_simp
  rw [e4]
  nth_rewrite 1 [e1]
  field_simp

end Crisis
