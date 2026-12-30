module

public import Dynamics.FineRight

/-!
# The branch with `b < t < 1` is fine
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- The weight `1/|S'|` for `b < t < 1`. -/
def gL (c b t : ℝ) : ℝ :=
  √(phi c (phi c t) * (phi c (phi c t) - b)) / (√(t * (t - b)) * PP c t)

/-- `N(t) = t - ln ln(1/t)`. -/
def Nt (t : ℝ) : ℝ := t + L (L t)

/-- The parameter interval of this branch. -/
def O0 (i : Idx w t₀ cs cm) : Set ℝ := Ioo i.b 1

/-! ### Parameter-free functions on `(0.82, 1)` -/

lemma L82 (h : t ∈ Ioo 0.82 1) : 0 < L t ∧ L t ≤ 0.2 := by
  have h0 : 0 < t := by linarith [h.1]
  refine ⟨L_pos h0 h.2, L_le_of h0 ?_⟩
  have := exp_ge_of_check (2 / 10) 1 8 (12214 / 10000) (by decide +kernel)
  push_cast at this; norm_num at this ⊢
  have := h.1; norm_num at this; nlinarith

lemma Nt_ge (h : t ∈ Ioo 0.82 1) : 2.33 ≤ Nt t := by
  obtain ⟨h1, h2⟩ := L82 h
  have : 1.6 ≤ L (L t) := by
    apply le_L_of h1
    have := exp_le_of_check (16 / 10) 4 8 (4954 / 1000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    nlinarith [exp_pos (8 / 5 : ℝ)]
  unfold Nt; linarith [h.1]

lemma hasDerivAt_Nt (h : t ∈ Ioo 0.82 1) : HasDerivAt Nt (1 + 1 / (t * L t)) t := by
  have h0 : 0 < t := by linarith [h.1]
  obtain ⟨h1, -⟩ := L82 h
  refine HasDerivAt.congr_deriv ((hasDerivAt_id t).add ((hasDerivAt_L h1).comp t (hasDerivAt_L h0))) ?_
  field_simp

lemma Nt_mono : MonotoneOn Nt (Ioo 0.82 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun s hs => (hasDerivAt_Nt hs).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_Nt (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' := interior_subset hs
  rw [(hasDerivAt_Nt hs').deriv]
  have := (L82 hs').1
  have : 0 < s := by linarith [hs'.1]
  positivity

/-- `N² ln(1/t)`. -/
def Q2 (t : ℝ) : ℝ := Nt t ^ 2 * L t

lemma hasDerivAt_Q2 (h : t ∈ Ioo 0.82 1) :
    HasDerivAt Q2 (Nt t / t * (2 * t * L t + 2 - Nt t)) t := by
  have h0 : 0 < t := by linarith [h.1]
  obtain ⟨h1, -⟩ := L82 h
  refine HasDerivAt.congr_deriv (((hasDerivAt_Nt h).pow 2).mul (hasDerivAt_L h0)) ?_
  simp only [Pi.pow_apply]
  push_cast; field_simp; ring

lemma Q2_anti : AntitoneOn Q2 (Ioo 0.825 1) := by
  have hsub : Ioo (0.825 : ℝ) 1 ⊆ Ioo 0.82 1 := Ioo_subset_Ioo_left (by norm_num)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun s hs => (hasDerivAt_Q2 (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_Q2 (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' := interior_subset hs
  rw [(hasDerivAt_Q2 (hsub hs')).deriv]
  have h0 : 0 < s := by linarith [hs'.1]
  have h1 := Nt_ge (hsub hs')
  have h2 : L s ≤ 0.193 := by
    apply L_le_of h0
    have := exp_ge_of_check (193 / 1000) 1 8 (12128 / 10000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    have := hs'.1; norm_num at this; nlinarith
  have h3 : 1.64 ≤ L (L s) := by
    apply le_L_of (L82 (hsub hs')).1
    have := exp_le_of_check (164 / 100) 4 10 (5156 / 1000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢
    nlinarith [exp_pos (41 / 25 : ℝ)]
  have h4 : 2 * s * L s ≤ 2 * 1 * 0.193 := by
    have := (L82 (hsub hs')).1; have := hs'.2; gcongr
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have : Nt s = s + L (L s) := rfl
  linarith [hs'.1]

section base
variable {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ}

lemma reg_of_N (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1)
    {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ici 2.33)) (hm : AntitoneOn Φ (Ici 2.33))
    (hb : ∀ x ∈ Ici (2.33 : ℝ), |Φ x| ≤ 1) : Reg e D fun _ t => Φ (Nt t) := by
  have h2 : ∀ t ∈ Ioo (0.82 : ℝ) 1, Nt t ∈ Ici (2.33 : ℝ) := fun t ht => Nt_ge ht
  exact Reg.base he (by norm_num) (Or.inr ⟨1, by norm_num, rfl⟩) (hΦ.comp (fun t ht =>
    (hasDerivAt_Nt ht).continuousAt.continuousWithinAt) h2)
    (Or.inr fun x hx y hy hxy => hm (h2 x hx) (h2 y hy) (Nt_mono hx hy hxy))
    (fun t ht => hb _ (h2 t ht)) hD

lemma reg_n (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1) : Reg e D fun _ t => (Nt t)⁻¹ := by
  refine reg_of_N he hD (Φ := fun x => x⁻¹) ?_ ?_ ?_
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

lemma reg_F1 (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1) : Reg e D fun _ t => exp (-Nt t) := by
  refine reg_of_N he hD (Φ := fun x => exp (-x)) (by fun_prop) ?_ ?_
  · exact fun x _ y _ hxy => exp_le_exp.mpr (by linarith)
  · intro x hx
    have : (2.33 : ℝ) ≤ x := hx
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]; linarith

lemma reg_F2 (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1) :
    Reg e D fun _ t => Nt t * exp (-Nt t) := by
  refine reg_of_N he hD (Φ := fun x => x * exp (-x)) (by fun_prop) ?_ ?_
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

lemma reg_t (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1) : Reg e D fun _ t => t :=
  Reg.base he (by norm_num) (Or.inr ⟨1, by norm_num, rfl⟩) continuousOn_id
    (Or.inl fun _ _ _ _ h => h) (M := 1) (fun x hx => by
      rw [abs_of_pos (by linarith [hx.1])]; exact hx.2.le) hD

lemma reg_l (he : Ctl e D) (hD : ∀ i, D i ⊆ Ioo 0.82 1) : Reg e D fun _ => L :=
  Reg.base he (by norm_num) (Or.inr ⟨1, by norm_num, rfl⟩)
    (fun t ht => (hasDerivAt_L (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (Or.inr fun x hx y _ h => neg_le_neg (log_le_log (by linarith [hx.1]) h)) (M := 1)
    (fun x hx => by
      have := L82 hx
      rw [abs_of_pos this.1]; linarith) hD

end base

lemma phi_eq (h : t ∈ Ioo 0.82 1) (c : ℝ) : phi c t = c * exp (-Nt t) := by
  obtain ⟨h1, -⟩ := L82 h
  have h2 : exp (-L (L t)) = L t := by
    rw [show -L (L t) = log (L t) by unfold L; ring, exp_log h1]
  unfold phi r Nt
  rw [neg_add, exp_add, h2]

namespace Idx

variable (i : Idx w t₀ cs cm)

lemma O0_sub : O0 i ⊆ Ioo 0.825 1 := Ioo_subset_Ioo_left (by linarith [i.sub.b_ge])
lemma O0_sub' : O0 i ⊆ Ioo 0.82 1 := Ioo_subset_Ioo_left (by linarith [i.sub.b_ge])

lemma pt (ht : t ∈ O0 i) : Pt i.c t := i.sub.pt ht.1.le ht.2

lemma lam_eq (ht : t ∈ O0 i) : L (phi i.c t) = L i.c + Nt t := by
  rw [(i.pt ht).Lam]; unfold Nt; ring

lemma phi2_eq (ht : t ∈ O0 i) : phi i.c (phi i.c t) = i.c * exp (-phi i.c t) * (L i.c + Nt t) := by
  rw [← i.lam_eq ht]; unfold phi r; ring

end Idx

section regs
variable {D : Idx w t₀ cs cm → Set ℝ}

lemma ctl_O0 : Ctl ee (O0 : Idx w t₀ cs cm → Set ℝ) := ctl_ee fun _ _ ht => ht.1.le

lemma reg_U (he : Ctl ee D) (hD : ∀ i, D i ⊆ O0 i) : Reg ee D fun i t => phi i.c t :=
  ((reg_F1 he fun i => (hD i).trans i.O0_sub').cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1)
    fun i => i.c_abs).congr fun i _ ht => phi_eq (i.O0_sub' (hD i ht)) _

/-- The factor `1/((1 + UΛ)(1 + t l))`. -/
lemma reg_den (hcm : 0 < cm) (he : Ctl ee D) (hD : ∀ i, D i ⊆ O0 i) :
    Reg ee D fun i t => ((1 + phi i.c t * L (phi i.c t)) * (1 + t * L t))⁻¹ := by
  have hD' := fun i => (hD i).trans i.O0_sub'
  have h1 := (reg_F1 he hD').cmul (a := fun i : Idx w t₀ cs cm => L i.c) (M := L cm)
    fun i => (i.Lc hcm).2
  have h2 : Reg ee D fun i t => phi i.c t * L (phi i.c t) :=
    ((h1.add (reg_F2 he hD')).cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1)
      fun i => i.c_abs).congr fun i t ht => by
        rw [i.lam_eq (hD i ht), phi_eq (hD' i ht)]; ring
  have one : Reg ee D fun _ _ => (1 : ℝ) := Reg.const (a := fun _ => 1) (M := 1) (by simp)
  refine ((one.add h2).mul (one.add ((reg_t he hD').mul (reg_l he hD')))).inv one_pos
    fun i t ht => ?_
  have Q := i.pt (hD i ht)
  have h3 : 0 ≤ phi i.c t * L (phi i.c t) := mul_nonneg Q.U0.le (by linarith [Q.LU])
  have h4 : 0 ≤ t * L t := mul_nonneg Q.t_pos.le Q.Lt.le
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

end regs

lemma PP_eq (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) : PP i.c t =
    (1 + phi i.c t * L (phi i.c t)) * (1 + t * L t) / (L (phi i.c t) * L t) := by
  have Q := i.pt ht
  have h1 : L (phi i.c t) ≠ 0 := by linarith [Q.LU]
  have h2 := Q.Lt.ne'
  unfold PP A; field_simp; ring

lemma one_lt_PP' (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) : 1 < PP i.c t := i.sub.one_lt_PP ht.1.le ht.2

lemma gL_le (i : Idx w t₀ cs cm) (ht : t ∈ O0 i) : gL i.c i.b t ≤ 0.917 := by
  have h1 := i.sub.speed_left ht.1.le ht.2
  have h2 := one_lt_PP' i ht
  have h3 := i.sub.le_phi2 ht.1.le ht.2
  have h0 := (i.pt ht).t_pos
  have hbt : 0 < t * (t - i.b) := mul_pos h0 (by linarith [ht.1])
  have h5 : 0 ≤ phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b) :=
    mul_nonneg (by linarith) (by linarith [ht.1])
  unfold gL
  rw [div_le_iff₀ (by positivity), sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt hbt.le]
  nlinarith

/-! ### Near `t = 1` -/

lemma reg_near_one (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1) (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Ici ((1 + bm) / 2)) fun i => gL i.c i.b := by
  have hD : ∀ i : Idx w t₀ cs cm, O0 i ∩ Ici ((1 + bm) / 2) ⊆ O0 i := fun i => inter_subset_left
  have he := (ctl_O0 (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono hD
  have hD' := fun i => (hD i).trans i.O0_sub'
  have one : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Ici ((1 + bm) / 2)) fun _ _ => (1 : ℝ) :=
    Reg.const (a := fun _ => 1) (M := 1) (by simp)
  have hY := one.add ((reg_n he hD').cmul (a := fun i : Idx w t₀ cs cm => L i.c) fun i => (i.Lc hcm).2)
  have hE := (reg_U he hD).neg.exp.cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1) fun i => i.c_abs
  have hQ : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Ici ((1 + bm) / 2)) fun _ => Q2 := by
    refine Reg.base he (p := 0.825) (M := 2) (by norm_num) (Or.inr ⟨1, by norm_num, rfl⟩) ?_
      (Or.inr Q2_anti) ?_ fun i => (hD i).trans i.O0_sub
    · exact fun t ht => (hasDerivAt_Q2 ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0.82 1 := ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨h1, h2⟩ := L82 ht'
      have h3 : L t = exp (-L (L t)) := by
        rw [show -L (L t) = log (L t) by unfold L; ring, exp_log h1]
      have h4 : 0 ≤ L (L t) := by
        have := Nt_ge ht'; unfold Nt at this; linarith [ht.2]
      have h5 := quadratic_le_exp_of_nonneg h4
      have h6 : 0 < t := by linarith [ht.1]
      unfold Q2
      rw [abs_of_nonneg (by positivity)]
      calc Nt t ^ 2 * L t ≤ (1 + L (L t)) ^ 2 * exp (-L (L t)) := by
            rw [← h3]
            have : Nt t ≤ 1 + L (L t) := by unfold Nt; linarith [ht.2]
            have := Nt_ge ht'
            gcongr
        _ ≤ 2 := by
            rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; nlinarith
  have hEY : ∀ i : Idx w t₀ cs cm, ∀ t ∈ O0 i ∩ Ici ((1 + bm) / 2),
      cm * exp (-1) ≤ i.c * exp (-phi i.c t) * (1 + L i.c * (Nt t)⁻¹) := by
    intro i t ht
    have Q := i.pt (hD i ht)
    have hc := i.sub.hc
    have h1 : exp (-1) ≤ exp (-phi i.c t) := exp_le_exp.mpr (by linarith [Q.U1])
    have h2 : 0 ≤ L i.c * (Nt t)⁻¹ := mul_nonneg (i.Lc hcm).1
      (inv_nonneg.mpr (by linarith [Nt_ge (hD' i ht)]))
    calc cm * exp (-1) ≤ i.c * exp (-phi i.c t) := by have := i.le; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hbτ := ((reg_n he hD').cmul (a := fun i : Idx w t₀ cs cm => i.b) (M := 1) fun i => i.b_abs).div
    (hE.mul hY) (by positivity : 0 < cm * exp (-1)) hEY
  have hτ : ∀ i : Idx w t₀ cs cm, ∀ t ∈ O0 i ∩ Ici ((1 + bm) / 2),
      i.b * (Nt t)⁻¹ / (i.c * exp (-phi i.c t) * (1 + L i.c * (Nt t)⁻¹)) =
        i.b / phi i.c (phi i.c t) := by
    intro i t ht
    have hN : Nt t ≠ 0 := by linarith [Nt_ge (hD' i ht)]
    have h1 : L i.c + Nt t ≠ 0 := by linarith [Nt_ge (hD' i ht), (i.Lc hcm).1]
    have hc := i.sub.hc.ne'
    rw [i.phi2_eq (hD i ht)]
    have h3 : 1 + L i.c * (Nt t)⁻¹ = (L i.c + Nt t) / Nt t := by field_simp; ring
    rw [h3]; field_simp
  have h1b := (one.sub hbτ).sqrt (δ := (1 - bm) / 2) (by linarith) fun i t ht => by
    have h2 := i.sub.le_phi2 (hD i ht).1.le (hD i ht).2
    have h3 : (1 + bm) / 2 ≤ t := ht.2
    have h4 := hb i
    have h5 := i.b_pos
    rw [hτ i t ht]
    have h6 : i.b / phi i.c (phi i.c t) ≤ i.b / t := by
      have := (i.pt (hD i ht)).t_pos; gcongr
    have h7 : i.b / t ≤ 1 - (1 - bm) / 2 := by
      have := (i.pt (hD i ht)).t_pos
      rw [div_le_iff₀ this]
      nlinarith [(hD i ht).2]
    linarith
  have ht := reg_t he hD'
  have hbt := (ht.mul (ht.sub (Reg.const (a := fun i : Idx w t₀ cs cm => i.b) (M := 1)
    fun i => i.b_abs))).sqrt (δ := 0.8 * ((1 - bm) / 2)) (by linarith) fun i t ht => by
      have h3 : (1 + bm) / 2 ≤ t := ht.2
      have h4 := hb i
      have h5 : 0.8 ≤ t := by linarith [(hD' i ht).1]
      have : (1 - bm) / 2 ≤ t - i.b := by linarith
      have : 0 ≤ (1 - bm) / 2 := by linarith
      gcongr
  have hbt' := hbt.inv (δ := √(0.8 * ((1 - bm) / 2))) (sqrt_pos.mpr (by linarith)) fun i t ht => by
      have h3 : (1 + bm) / 2 ≤ t := ht.2
      have h4 := hb i
      have h5 : 0.8 ≤ t := by linarith [(hD' i ht).1]
      have : (1 - bm) / 2 ≤ t - i.b := by linarith
      have : 0 ≤ (1 - bm) / 2 := by linarith
      apply sqrt_le_sqrt; gcongr
  refine (((hE.mul (hY.mul hY)).mul hQ).mul (h1b.mul (hbt'.mul (reg_den hcm he hD)))).congr
    fun i t ht => ?_
  have hN : Nt t ≠ 0 := by linarith [Nt_ge (hD' i ht)]
  have h1 : L i.c + Nt t ≠ 0 := by linarith [Nt_ge (hD' i ht), (i.Lc hcm).1]
  have hc := i.sub.hc
  have h2 := i.sub.le_phi2 (hD i ht).1.le (hD i ht).2
  have Q := i.pt (hD i ht)
  have hτ0 : 0 < phi i.c (phi i.c t) := Q.t_pos.trans_le h2
  have e1 : √(phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b)) =
      phi i.c (phi i.c t) * √(1 - i.b / phi i.c (phi i.c t)) := by
    rw [show phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b) =
      phi i.c (phi i.c t) ^ 2 * (1 - i.b / phi i.c (phi i.c t)) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hτ0.le]
  have h3 : 1 + L i.c * (Nt t)⁻¹ = (L i.c + Nt t) / Nt t := by field_simp; ring
  have e2 : phi i.c (phi i.c t) = i.c * exp (-phi i.c t) * (L i.c + Nt t) := i.phi2_eq (hD i ht)
  unfold gL
  rw [e1, PP_eq i (hD i ht), hτ i t ht, h3]
  have h5 : L (phi i.c t) = L i.c + Nt t := i.lam_eq (hD i ht)
  rw [h5]
  have h6 := Q.Lt.ne'
  have h7 : 1 + phi i.c t * (L i.c + Nt t) ≠ 0 := by
    have : 0 ≤ phi i.c t * L (phi i.c t) := mul_nonneg Q.U0.le (by linarith [Q.LU])
    rw [h5] at this; linarith
  have h8 : 1 + t * L t ≠ 0 := by
    have : 0 ≤ t * L t := mul_nonneg Q.t_pos.le Q.Lt.le
    linarith
  have h9 : √(t * (t - i.b)) ≠ 0 :=
    (sqrt_pos.mpr (mul_pos Q.t_pos (by linarith [(hD i ht).1]))).ne'
  generalize √(1 - i.b / phi i.c (phi i.c t)) = s at *
  rw [e2]
  unfold Q2
  field_simp

/-! ### Near `t = b` -/

/-- The derivative of `τ`. -/
def dtau (c t : ℝ) : ℝ := phi c (phi c t) * PP c t / t

/-- A uniform bound for the second derivative of `τ` on `[b, t₂]`. -/
lemma dtau_bound (hcm : 0 < cm) {t₂ : ℝ} (h2 : t₂ < 1) : ∃ C, 0 ≤ C ∧ ∀ i : Idx w t₀ cs cm,
    ∀ t ∈ Icc i.b t₂, ∃ g', HasDerivAt (dtau i.c) g' t ∧ 0 ≤ g' ∧ g' ≤ C ∧ dtau i.c t ≤ C := by
  rcases le_or_gt t₂ 0 with h0 | h0
  · exact ⟨0, le_rfl, fun i t ht => absurd (ht.1.trans ht.2) (by linarith [i.b_pos])⟩
  have hl := L_pos h0 h2
  set l₂ := L t₂ with hl₂
  set p := 1 + 1 / l₂ with hp
  set τ₂ := |L cm| + 1 + |L l₂| with hτ₂
  refine ⟨τ₂ * p / 0.8 * p / 0.8 + τ₂ * ((1 + 1 / l₂ ^ 2) / 0.8) / 0.8 + τ₂ * p / 0.8, by positivity,
    fun i t ht => ?_⟩
  have ht1 : t < 1 := ht.2.trans_lt h2
  have Q := i.sub.pt ht.1 ht1
  have ht0 := Q.t_pos
  refine ⟨_, (Q.hasDerivAt_phi2.mul Q.hasDerivAt_PP).div (hasDerivAt_id t) ht0.ne', ?_, ?_⟩
  all_goals simp only [Pi.mul_apply, mul_one]
  · have h3 := i.sub.one_lt_PP ht.1 ht1
    have h4 := Q.PP_deriv_nonneg
    have h5 : 0 < phi i.c (phi i.c t) := ht0.trans_le (i.sub.le_phi2 ht.1 ht1)
    generalize (A (phi i.c t) * E t - E (phi i.c t) * A t ^ 2) / t = P' at *
    generalize PP i.c t = P at *
    generalize phi i.c (phi i.c t) = τ at *
    apply div_nonneg _ (sq_nonneg t)
    have e : (τ * P / t * P + τ * P') * t - τ * P = τ * (P ^ 2 - P) + τ * P' * t := by
      field_simp; ring
    rw [e]
    have : 0 ≤ P ^ 2 - P := by nlinarith
    positivity
  · have h3 := i.sub.one_lt_PP ht.1 ht1
    have h4 := Q.PP_deriv_nonneg
    have h5 : 0 < phi i.c (phi i.c t) := ht0.trans_le (i.sub.le_phi2 ht.1 ht1)
    have h8 : 0.8 ≤ t := by linarith [Q.t0]
    have hlt : l₂ ≤ L t := neg_le_neg (log_le_log ht0 ht.2)
    have hAU : A (phi i.c t) ≤ 1 := by
      have : 1 / L (phi i.c t) ≤ 1 / 3.5 := by have := Q.LU; gcongr
      unfold A; linarith [Q.U1]
    have hAU0 : 0 ≤ A (phi i.c t) := (A_pos Q.U0 Q.U_lt).le
    have hP : PP i.c t ≤ p := by
      unfold PP
      have : A t ≤ p := by
        unfold A; rw [hp]
        have : 1 / L t ≤ 1 / l₂ := one_div_le_one_div_of_le hl hlt
        linarith
      calc _ ≤ 1 * p := mul_le_mul hAU this (A_pos ht0 ht1).le zero_le_one
        _ = p := one_mul p
    have hP' : (A (phi i.c t) * E t - E (phi i.c t) * A t ^ 2) / t ≤ (1 + 1 / l₂ ^ 2) / 0.8 := by
      have h9 : E t ≤ 1 + 1 / l₂ ^ 2 := by
        unfold E
        have : 1 / L t ^ 2 ≤ 1 / l₂ ^ 2 := by gcongr
        linarith
      have h10 : 0 ≤ E (phi i.c t) * A t ^ 2 := mul_nonneg (E_pos Q.U0 Q.U_lt).le (sq_nonneg _)
      have h11 : A (phi i.c t) * E t ≤ 1 * (1 + 1 / l₂ ^ 2) :=
        mul_le_mul hAU h9 (E_pos ht0 ht1).le zero_le_one
      apply div_le_div₀ (by positivity) (by linarith) (by norm_num) h8
    have hτ : phi i.c (phi i.c t) ≤ τ₂ := by
      have h9 : phi i.c (phi i.c t) = i.c * exp (-phi i.c t) * L (phi i.c t) := by unfold phi r; ring
      have h10 : i.c * exp (-phi i.c t) ≤ 1 := by
        have : exp (-phi i.c t) ≤ 1 := exp_le_one_iff.mpr (by linarith [Q.U0])
        exact (mul_le_of_le_one_left (exp_pos _).le i.c_lt_one.le).trans this
      have h11 : L (phi i.c t) ≤ τ₂ := by
        rw [Q.Lam, hτ₂]
        have a1 := (le_abs_self _).trans ((i.Lc hcm).2.trans (le_abs_self _))
        have a2 : L (L t) ≤ L l₂ := neg_le_neg (log_le_log hl hlt)
        linarith [le_abs_self (L l₂)]
      rw [h9]
      calc _ ≤ 1 * L (phi i.c t) := by have := Q.LU; gcongr
        _ ≤ _ := by linarith
    have hτ0 : 0 ≤ τ₂ := by positivity
    unfold dtau
    generalize (A (phi i.c t) * E t - E (phi i.c t) * A t ^ 2) / t = P' at *
    generalize PP i.c t = P at *
    generalize phi i.c (phi i.c t) = τ at *
    have hp0 : 0 ≤ p := by linarith
    have e : ((τ * P / t * P + τ * P') * t - τ * P) / t ^ 2 =
        τ * P / t * P / t + τ * P' / t - τ * P / t ^ 2 := by field_simp
    rw [e]
    have b1 : τ * P / t * P / t ≤ τ₂ * p / 0.8 * p / 0.8 := by gcongr
    have b2 : τ * P' / t ≤ τ₂ * ((1 + 1 / l₂ ^ 2) / 0.8) / 0.8 := by gcongr
    have b3 : 0 ≤ τ * P / t ^ 2 := by positivity
    have b4 : τ * P / t ≤ τ₂ * p / 0.8 := by gcongr
    have b5 : 0 ≤ τ₂ * p / 0.8 := by positivity
    have b6 : 0 ≤ τ₂ * p / 0.8 * p / 0.8 := by positivity
    have b7 : 0 ≤ τ₂ * ((1 + 1 / l₂ ^ 2) / 0.8) / 0.8 := by positivity
    constructor <;> linarith

/-- The slope of `τ` from `b`. -/
def R2 (c b t : ℝ) : ℝ := (phi c (phi c t) - b) / (t - b)

lemma R2_mono_lip (hcm : 0 < cm) {t₂ : ℝ} (h2 : t₂ < 1) : ∃ C, 0 ≤ C ∧ ∀ i : Idx w t₀ cs cm,
    (∀ x ∈ Ioc i.b t₂, R2 i.c i.b x ≤ C) ∧
    ∀ x ∈ Ioc i.b t₂, ∀ y ∈ Ioc i.b t₂, x ≤ y →
      0 ≤ R2 i.c i.b y - R2 i.c i.b x ∧ R2 i.c i.b y - R2 i.c i.b x ≤ C * (y - x) := by
  obtain ⟨C, hC, key⟩ := dtau_bound (w := w) (t₀ := t₀) (cs := cs) hcm h2
  refine ⟨C, hC, fun i => ?_⟩
  have hmono : ∀ s ∈ Icc i.b t₂, ∀ t ∈ Icc i.b t₂, s ≤ t →
      0 ≤ dtau i.c t - dtau i.c s ∧ dtau i.c t - dtau i.c s ≤ C * (t - s) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · simp
    choose! g' hg' using key i
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (dtau i.c) g' hst
      (fun u hu => (hg' u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩).1.continuousAt.continuousWithinAt)
      fun u hu => (hg' u ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩).1
    have h3 := hg' ξ ⟨hs.1.trans hξ.1.le, hξ.2.le.trans ht.2⟩
    have h4 : 0 < t - s := by linarith
    rw [eq_div_iff h4.ne'] at e
    rw [← e]
    exact ⟨mul_nonneg h3.2.1 h4.le, by have := h3.2.2.1; gcongr⟩
  have hR : ∀ t ∈ Ioc i.b t₂, ∃ ξ ∈ Ioo i.b t, R2 i.c i.b t = dtau i.c ξ := by
    intro t ht
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun t => phi i.c (phi i.c t)) (dtau i.c) ht.1
      (fun u hu => (i.sub.pt hu.1 ((hu.2.trans ht.2).trans_lt h2)).hasDerivAt_phi2.continuousAt.continuousWithinAt)
      fun u hu => (i.sub.pt hu.1.le ((hu.2.le.trans ht.2).trans_lt h2)).hasDerivAt_phi2
    refine ⟨ξ, hξ, ?_⟩
    rw [e]; simp only [i.sub.phi_phi_b]; rfl
  have hd : ∀ t ∈ Ioc i.b t₂, HasDerivAt (R2 i.c i.b) ((dtau i.c t - R2 i.c i.b t) / (t - i.b)) t := by
    intro t ht
    have h3 : t - i.b ≠ 0 := by linarith [ht.1]
    refine HasDerivAt.congr_deriv (((i.sub.pt ht.1.le (ht.2.trans_lt h2)).hasDerivAt_phi2.sub_const i.b).div
      ((hasDerivAt_id t).sub_const i.b) h3) ?_
    unfold dtau R2; field_simp
  have hb : ∀ t ∈ Ioc i.b t₂, 0 ≤ (dtau i.c t - R2 i.c i.b t) / (t - i.b) ∧
      (dtau i.c t - R2 i.c i.b t) / (t - i.b) ≤ C := by
    intro t ht
    obtain ⟨ξ, hξ, e⟩ := hR t ht
    have h3 := hmono ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩ t ⟨ht.1.le, ht.2⟩ hξ.2.le
    have h4 : 0 < t - i.b := by linarith [ht.1]
    rw [e]
    refine ⟨div_nonneg h3.1 h4.le, ?_⟩
    rw [div_le_iff₀ h4]
    refine h3.2.trans ?_
    have := hξ.1; gcongr
  constructor
  · intro x hx
    obtain ⟨ξ, hξ, e⟩ := hR x hx
    rw [e]
    obtain ⟨_, -, -, -, h⟩ := key i ξ ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
    exact h
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (R2 i.c i.b) _ hxy
    (fun u hu => (hd u ⟨hx.1.trans_le hu.1, hu.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    fun u hu => hd u ⟨hx.1.trans hu.1, hu.2.le.trans hy.2⟩
  have h3 := hb ξ ⟨hx.1.trans hξ.1, hξ.2.le.trans hy.2⟩
  have h4 : 0 < y - x := by linarith
  rw [eq_div_iff h4.ne'] at e
  rw [← e]
  exact ⟨mul_nonneg h3.1 h4.le, by have := h3.2; gcongr⟩

lemma reg_near_b (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1) (hb82 : 0.8 < bm) :
    Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Iic ((1 + bm) / 2)) fun i => gL i.c i.b := by
  set t₂ := (1 + bm) / 2 with ht₂
  have h2 : t₂ < 1 := by linarith
  have hD : ∀ i : Idx w t₀ cs cm, O0 i ∩ Iic t₂ ⊆ O0 i := fun i => inter_subset_left
  have he := (ctl_O0 (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono hD
  have hD' := fun i => (hD i).trans i.O0_sub'
  have one : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Iic t₂) fun _ _ => (1 : ℝ) :=
    Reg.const (a := fun _ => 1) (M := 1) (by simp)
  obtain ⟨C, hC, hR⟩ := R2_mono_lip (w := w) (t₀ := t₀) (cs := cs) hcm h2
  have hmem : ∀ i : Idx w t₀ cs cm, ∀ t ∈ O0 i ∩ Iic t₂, t ∈ Ioc i.b t₂ := fun i t ht => ⟨ht.1.1, ht.2⟩
  have hR2 : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Iic t₂) fun i => R2 i.c i.b := by
    obtain ⟨CC, hCC, hctl⟩ := he
    have hnn : ∀ i : Idx w t₀ cs cm, ∀ t ∈ O0 i ∩ Iic t₂, 0 ≤ R2 i.c i.b t := fun i t ht =>
      div_nonneg (by linarith [i.sub.le_phi2 ht.1.1.le ht.1.2, ht.1.1]) (by linarith [ht.1.1])
    have hbd : ∀ i : Idx w t₀ cs cm, ∀ t ∈ O0 i ∩ Iic t₂, |R2 i.c i.b t| ≤ C := fun i t ht => by
      rw [abs_of_nonneg (hnn i t ht)]; exact (hR i).1 t (hmem i t ht)
    refine Reg.of_mono (fun i => Or.inl fun x hx y hy hxy => by
      linarith [((hR i).2 x (hmem i x hx) y (hmem i y hy) hxy).1]) hC hbd fun ε hε => ?_
    refine ⟨ε / (CC * (C + 1)), by positivity, fun i x hx y hy hxy hd => ?_⟩
    have h3 := (hR i).2 x (hmem i x hx) y (hmem i y hy) hxy
    have h4 := hctl i x hx y hy hxy
    have hx0 : 0 < x := i.b_pos.trans hx.1.1
    have hy0 : 0 < y := i.b_pos.trans hy.1.1
    have h5 : y - x ≤ |1 / y - 1 / x| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hx0 hxy)),
        div_sub_div _ _ hx0.ne' hy0.ne', le_div_iff₀ (by positivity)]
      have : x * y ≤ 1 := (mul_le_of_le_one_left hy0.le hx.1.2.le).trans hy.1.2.le
      nlinarith
    rw [abs_of_nonneg h3.1]
    calc _ ≤ C * (y - x) := h3.2
      _ ≤ (C + 1) * (CC * (ε / (CC * (C + 1)))) := by
          have : y - x ≤ CC * (ε / (CC * (C + 1))) := (h5.trans h4).trans (by gcongr)
          have : 0 ≤ y - x := by linarith
          gcongr; linarith
      _ = ε := by field_simp
  have hR2' := hR2.sqrt_mono (fun i t ht =>
      div_nonneg (by linarith [i.sub.le_phi2 ht.1.1.le ht.1.2, ht.1.1]) (by linarith [ht.1.1]))
    fun i => Or.inl fun x hx y hy hxy => by
      linarith [((hR i).2 x (hmem i x hx) y (hmem i y hy) hxy).1]
  have ht := reg_t he hD'
  have hN : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Iic t₂) fun _ => Nt := by
    have h3 : (t₂ + 1) / 2 ∈ Ioo 0.82 1 := ⟨by linarith, by linarith⟩
    have hsub : Ioo 0.82 ((t₂ + 1) / 2) ⊆ Ioo 0.82 1 := Ioo_subset_Ioo_right h3.2.le
    refine Reg.base he (p := 0.82) (M := Nt ((t₂ + 1) / 2)) (by norm_num) (Or.inr ⟨_, h3.1, rfl⟩)
      (fun t ht => (hasDerivAt_Nt (hsub ht)).continuousAt.continuousWithinAt)
      (Or.inl (Nt_mono.mono hsub)) (fun t ht => ?_)
      fun i t ht => ⟨(hD' i ht).1, by have := mem_Iic.mp ht.2; linarith⟩
    rw [abs_of_nonneg (by linarith [Nt_ge (hsub ht)])]
    exact Nt_mono (hsub ht) h3 ht.2.le
  have hΛ : Reg ee (fun i : Idx w t₀ cs cm => O0 i ∩ Iic t₂) fun i t => L (phi i.c t) :=
    ((Reg.const (a := fun i : Idx w t₀ cs cm => L i.c) (M := L cm) fun i => (i.Lc hcm).2).add
      hN).congr fun i t ht => i.lam_eq (hD i ht)
  have hE := (reg_U he hD).neg.exp.cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1) fun i => i.c_abs
  have hτ := (((hE.mul hΛ).mul (ht.inv (δ := 0.8) (by norm_num) fun i t ht => by
    linarith [(hD' i ht).1])).sqrt (δ := 1) one_pos fun i t ht => by
      have h3 := i.sub.le_phi2 (hD i ht).1.le (hD i ht).2
      have h4 := (i.pt (hD i ht)).t_pos
      rw [i.phi2_eq (hD i ht), ← i.lam_eq (hD i ht)] at h3
      rw [← div_eq_mul_inv, one_le_div h4]; exact h3)
  refine ((hR2'.mul hτ).mul ((hΛ.mul (reg_l he hD')).mul (reg_den hcm he hD))).congr fun i t ht => ?_
  have Q := i.pt (hD i ht)
  have h3 := i.sub.le_phi2 (hD i ht).1.le (hD i ht).2
  have h4 := (hD i ht).1
  have e2 : phi i.c (phi i.c t) = i.c * exp (-phi i.c t) * L (phi i.c t) := by unfold phi r; ring
  have h0 := Q.t_pos
  unfold gL
  have hnn : 0 ≤ R2 i.c i.b t := div_nonneg (by linarith) (by linarith)
  rw [PP_eq i (hD i ht), ← e2, ← sqrt_mul hnn]
  have h5 : √(phi i.c (phi i.c t) * (phi i.c (phi i.c t) - i.b)) =
      √(R2 i.c i.b t * (phi i.c (phi i.c t) * t⁻¹)) * √(t * (t - i.b)) := by
    rw [← sqrt_mul (mul_nonneg hnn (mul_nonneg (h0.le.trans h3) (inv_nonneg.mpr h0.le)))]
    congr 1
    have : t - i.b ≠ 0 := by linarith
    unfold R2; field_simp
  rw [h5]
  have h9 : √(t * (t - i.b)) ≠ 0 := (sqrt_pos.mpr (mul_pos h0 (by linarith))).ne'
  have h6 := Q.Lt.ne'
  have h7 : L (phi i.c t) ≠ 0 := by linarith [Q.LU]
  have h8 : 1 + phi i.c t * L (phi i.c t) ≠ 0 := by
    have : 0 ≤ phi i.c t * L (phi i.c t) := mul_nonneg Q.U0.le (by linarith [Q.LU])
    linarith
  have h10 : 1 + t * L t ≠ 0 := by
    have : 0 ≤ t * L t := mul_nonneg h0.le Q.Lt.le
    linarith
  field_simp

theorem fine_zero (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1) (hb82 : 0.8 < bm)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    ∃ ρ > 0, ∀ i : Idx w t₀ cs cm, FineE (ee i) (gL i.c i.b) (O0 i) 0.995 ρ :=
  fine_of_reg (Reg.glue (fun _ => ordConnected_Ioo) (fun i => i.mono_e.mono fun _ ht => ht.1.le)
    ((1 + bm) / 2) (reg_near_b hcm hbm hb82) (reg_near_one hcm hbm hb)) (G := 0.917)
    (by norm_num) (by norm_num) fun i _ ht => gL_le i ht

end Crisis
