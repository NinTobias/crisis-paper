import Dynamics.WeightRight

/-!
# The two branches with `t > 1` are fine
-/

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- `τ` as a function of `D`. -/
def TD (w c d : ℝ) : ℝ := c * exp (kap w * c * exp (-d)) * (L (kap w * c) + d)

lemma tau_eq_TD (W : IsOmega w) (ht : 1 < t) : tau w c t = TD w c (Dt w t) := by
  unfold tau TD; rw [uu_eq W ht]; rfl

/-- `(τ - b)/D` increases with `D`. -/
lemma RD_mono (i : Idx w t₀ cs cm) : MonotoneOn (fun d => (TD w i.c d - i.b) / d) (Ioi 0) := by
  have hc := i.sub.hc
  have hk := kap_pos i.sub.W
  set v := kap w * i.c with hv
  have hv0 : 0 < v := mul_pos hk hc
  set l := L v with hl
  have hl2 : 3.9 ≤ l := by linarith [i.sub.lam0.1]
  have hd : ∀ d ∈ Ioi (0 : ℝ), HasDerivAt (fun d => (TD w i.c d - i.b) / d)
      ((i.c * exp (v * exp (-d)) * (d * (1 - v * exp (-d) * (l + d)) - (l + d)) + i.b) / d ^ 2) d := by
    intro d hd
    have hd0 : d ≠ 0 := ne_of_gt hd
    have h1 : HasDerivAt (fun d => exp (-d)) (-exp (-d)) d := by
      simpa using (hasDerivAt_neg d).exp
    have h2 := (((h1.const_mul v).exp.const_mul i.c).mul ((hasDerivAt_id d).const_add l)).sub_const i.b
    refine HasDerivAt.congr_deriv (h2.div (hasDerivAt_id d) hd0) ?_
    simp only [id, Pi.mul_apply]
    field_simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  have hs' : 0 < s := interior_subset hs
  rw [(hd s hs').deriv]
  refine div_nonneg ?_ (sq_nonneg s)
  have hb : i.c * exp v * l ≤ i.b := i.sub.beta_le
  have h3 : exp (v * exp (-s)) * (1 + v * (1 - exp (-s))) ≤ exp v := by
    have := add_one_le_exp (v * (1 - exp (-s)))
    calc _ ≤ exp (v * exp (-s)) * exp (v * (1 - exp (-s))) := by gcongr; linarith
      _ = exp v := by rw [← exp_add]; ring_nf
  have h4 : s * exp (-s) * (l + s) ≤ l * (1 - exp (-s)) := by
    have h5 := quadratic_le_exp_of_nonneg hs'.le
    have h6 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
    have h7 : s * (l + s) ≤ l * (exp s - 1) := by nlinarith [sq_nonneg s]
    calc s * exp (-s) * (l + s) = exp (-s) * (s * (l + s)) := by ring
      _ ≤ exp (-s) * (l * (exp s - 1)) := by gcongr
      _ = l * (exp (-s) * exp s - exp (-s)) := by ring
      _ = _ := by rw [h6]
  have h5 : i.c * exp (v * exp (-s)) * (l * (1 + v * (1 - exp (-s)))) ≤ i.b := by
    calc _ = i.c * (exp (v * exp (-s)) * (1 + v * (1 - exp (-s)))) * l := by ring
      _ ≤ i.c * exp v * l := by gcongr
      _ ≤ i.b := hb
  have h6 : i.c * exp (v * exp (-s)) * (v * (s * exp (-s) * (l + s))) ≤
      i.c * exp (v * exp (-s)) * (v * (l * (1 - exp (-s)))) := by gcongr
  nlinarith

lemma RR_mono (i : Idx w t₀ cs cm) {s t : ℝ} (hs : 1 < s) (ht : 1 < t) (h0 : 0 < Dt w s)
    (h : Dt w s ≤ Dt w t) : RR w i.c i.b s ≤ RR w i.c i.b t := by
  unfold RR
  rw [tau_eq_TD i.sub.W hs, tau_eq_TD i.sub.W ht]
  exact RD_mono i h0 (h0.trans_le h) h

lemma RR_le_one (i : Idx w t₀ cs cm) (ht : 1 < t) (h2 : t ≠ 1 / w) : RR w i.c i.b t ≤ 1 := by
  have W := i.sub.W
  have hD := Dt_pos W ht h2
  have hc := i.sub.hc
  have hv0 : 0 < kap w * i.c := mul_pos (kap_pos W) hc
  have hl := i.sub.lam0
  unfold RR
  rw [div_le_one hD]
  have h1 : tau w i.c t ≤ i.c * exp (kap w * i.c) * (L (kap w * i.c) + Dt w t) := by
    have : uu i.c t ≤ kap w * i.c := by
      rw [uu_eq W ht]
      exact mul_le_of_le_one_right hv0.le (exp_le_one_iff.mpr (by linarith))
    unfold tau Lam; gcongr; linarith
  have h3 : i.c * exp (kap w * i.c) * L (kap w * i.c) ≤ i.b := i.sub.beta_le
  have h4 : i.c * exp (kap w * i.c) ≤ 1 := by
    have h5 : exp (kap w * i.c) ≤ 3 :=
      (exp_le_exp.mpr (by linarith : kap w * i.c ≤ 1)).trans (by linarith [exp_one_lt_d9])
    have h6 : i.c ≤ 0.21 := by linarith [i.sub.hle, i.sub.num.hi]
    calc i.c * exp (kap w * i.c) ≤ 0.21 * 3 := by gcongr
      _ ≤ 1 := by norm_num
  nlinarith

/-- The two branches with `t > 1`. -/
def OL (i : Idx w t₀ cs cm) : Set ℝ := {t | 1 < t ∧ t < 1 / w ∧ i.b < tau w i.c t}
def OR (i : Idx w t₀ cs cm) : Set ℝ := {t | 1 / w < t ∧ i.b < tau w i.c t}

lemma tau_mono (i : Idx w t₀ cs cm) {s t : ℝ} (hs : 1 < s) (ht : 1 < t) (h0 : 0 < Dt w s)
    (h : Dt w s ≤ Dt w t) (hb : i.b < tau w i.c s) : i.b < tau w i.c t := by
  have h1 := RR_mono i hs ht h0 h
  have h2 : 0 < RR w i.c i.b s := div_pos (by linarith) h0
  have h3 : 0 < RR w i.c i.b t := h2.trans_le h1
  have := (div_pos_iff_of_pos_right (h0.trans_le h)).mp h3
  linarith

lemma OL_down (i : Idx w t₀ cs cm) {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) (ht : t ∈ OL i) : s ∈ OL i := by
  have W := i.sub.W
  have h2 := hst.trans_lt ht.2.1
  exact ⟨hs, h2, tau_mono i ht.1 hs (Dt_pos W ht.1 ht.2.1.ne)
    (Dt_anti W ⟨hs, h2.le⟩ ⟨ht.1, ht.2.1.le⟩ hst) ht.2.2⟩

lemma OR_up (i : Idx w t₀ cs cm) {s t : ℝ} (hs : s ∈ OR i) (hst : s ≤ t) : t ∈ OR i := by
  have W := i.sub.W
  have h1 := one_lt_winv W
  have h2 := hs.1.trans_le hst
  exact ⟨h2, tau_mono i (h1.trans hs.1) (h1.trans h2) (Dt_pos W (h1.trans hs.1) hs.1.ne')
    (Dt_mono W hs.1.le h2.le hst) hs.2⟩

lemma OL_ord (i : Idx w t₀ cs cm) : (OL i).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => OL_down i (hx.1.trans_le hz.1) hz.2 hy⟩

lemma OR_ord (i : Idx w t₀ cs cm) : (OR i).OrdConnected :=
  ⟨fun _ hx _ _ _ hz => OR_up i hx hz.1⟩

lemma one_lt_OL (i : Idx w t₀ cs cm) {t : ℝ} (ht : t ∈ OL i) : 1 < t := ht.1
lemma one_lt_OR (i : Idx w t₀ cs cm) {t : ℝ} (ht : t ∈ OR i) : 1 < t :=
  (one_lt_winv i.sub.W).trans ht.1

/-! ### Upper bounds for the weight -/

lemma gR_le_of (i : Idx w t₀ cs cm) (h1 : 1 < t) (h2 : t ≠ 1 / w) (hb : i.b < tau w i.c t)
    {ρ G : ℝ} (hG : 0 ≤ G) (hρ : 1 ≤ G ^ 2 * ρ)
    (h : ρ * (tau w i.c t * (tau w i.c t - i.b)) ≤
      (1 / Lam w i.c t - uu i.c t) ^ 2 * rr t ^ 2 * (t * (t - i.b))) : gR w i.c i.b t ≤ G := by
  have W := i.sub.W
  have hL := i.Lam_ge h1
  have hu := i.uL h1
  have hb1 := i.sub.H.b_lt_one
  have hτ := i.tau_pos h1
  have hr : rr t ≠ 0 := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (rr_neg W h1 h).ne
    · exact (rr_pos W h).ne'
  have hq : 0 < 1 / Lam w i.c t - uu i.c t := by
    have : 1 / Lam w i.c t - uu i.c t = (1 - uu i.c t * Lam w i.c t) / Lam w i.c t := by field_simp
    rw [this]; apply div_pos <;> linarith
  have ha := abs_pos.mpr hr
  have hbt : 0 < t * (t - i.b) := mul_pos (by linarith) (by linarith)
  unfold gR
  rw [div_le_iff₀ (by positivity), sqrt_le_left (by positivity)]
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hbt.le, sq_abs]
  have h5 : 0 ≤ tau w i.c t * (tau w i.c t - i.b) := mul_nonneg hτ.le (by linarith)
  calc tau w i.c t * (tau w i.c t - i.b) ≤ G ^ 2 * ρ * (tau w i.c t * (tau w i.c t - i.b)) :=
        le_mul_of_one_le_left h5 hρ
    _ = G ^ 2 * (ρ * (tau w i.c t * (tau w i.c t - i.b))) := by ring
    _ ≤ G ^ 2 * ((1 / Lam w i.c t - uu i.c t) ^ 2 * rr t ^ 2 * (t * (t - i.b))) := by gcongr
    _ = _ := by ring

lemma gR_le (i : Idx w t₀ cs cm) (h1 : 1 < t) (h2 : t ≠ 1 / w) (hb : i.b < tau w i.c t) :
    gR w i.c i.b t ≤ 0.9804 :=
  gR_le_of i h1 h2 hb (by norm_num) (by norm_num) (speed_right i.sub h1)

lemma gR_le_near (i : Idx w t₀ cs cm) (h1 : 1.76 ≤ t) (h1' : t ≤ 1.766) (h2 : t ≠ 1 / w)
    (hb : i.b < tau w i.c t) : gR w i.c i.b t ≤ 0.4939 :=
  gR_le_of i (by linarith) h2 hb (by norm_num) (by norm_num) (speed_right_near i.sub h1 h1')

/-! ### The part near the critical point -/

lemma near_fine {D : Idx w t₀ cs cm → Set ℝ} {R om g : Idx w t₀ cs cm → ℝ → ℝ}
    (hom : Reg ee D om) (h0 : ∀ i, ∀ t ∈ D i, 0 ≤ om i t) (hR0 : ∀ i, ∀ t ∈ D i, 0 ≤ R i t)
    (hR1 : ∀ i, ∀ t ∈ D i, R i t ≤ 1) (hg : ∀ i, ∀ t ∈ D i, g i t = R i t * om i t)
    (hm : ∀ i, MonotoneOn (R i) (D i) ∨ AntitoneOn (R i) (D i))
    (hle : ∀ i, ∀ t ∈ D i, g i t ≤ 0.4939) :
    ∃ ρ > 0, ∀ i, FineE (ee i) (g i) (D i) 0.991 ρ := by
  obtain ⟨⟨K, k1, k2⟩, -⟩ := hom
  obtain ⟨ρ, hρ, h1⟩ := k2 0.001 (by norm_num)
  refine ⟨ρ, hρ, fun i N hN hd => ⟨0.4939, 0.4969, by norm_num, by norm_num,
    fun z hz => hle i z (hN hz), ?_, by norm_num⟩⟩
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x)⟩
  have hsm : ∀ x ∈ N, ∀ y ∈ N, x ≤ y → K i y - K i x ≤ 0.001 := fun x hx y hy hxy =>
    h1 i x (hN hx) y (hN hy) hxy (hd x hx y hy hxy)
  have hos : ∀ x ∈ N, ∀ y ∈ N, om i x ≤ om i y + 0.001 := by
    intro x hx y hy
    rcases le_total x y with q | q
    · have := abs_le.mp (k1 i x (hN hx) y (hN hy) q); linarith [hsm x hx y hy q]
    · have := abs_le.mp (k1 i y (hN hy) x (hN hx) q); linarith [hsm y hy x hx q]
  have hC0 := h0 i y₀ (hN hy₀)
  -- the increment of the product
  have hprod : ∀ x ∈ N, ∀ y ∈ N, x ≤ y → |g i y - g i x| ≤
      (om i y₀ + 0.001) * |R i y - R i x| + (K i y - K i x) := by
    intro x hx y hy hxy
    rw [hg i x (hN hx), hg i y (hN hy)]
    have e := k1 i x (hN hx) y (hN hy) hxy
    calc |R i y * om i y - R i x * om i x| = |om i y * (R i y - R i x) + R i x * (om i y - om i x)| := by
          ring_nf
      _ ≤ |om i y * (R i y - R i x)| + |R i x * (om i y - om i x)| := abs_add_le _ _
      _ = om i y * |R i y - R i x| + R i x * |om i y - om i x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (h0 i y (hN hy)), abs_of_nonneg (hR0 i x (hN hx))]
      _ ≤ (om i y₀ + 0.001) * |R i y - R i x| + 1 * (K i y - K i x) :=
          add_le_add (mul_le_mul_of_nonneg_right (hos y hy y₀ hy₀) (abs_nonneg _))
            (mul_le_mul (hR1 i x (hN hx)) e (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hbig : ∀ x ∈ N, (om i y₀ + 0.001) * R i x ≤ 0.4959 := by
    intro x hx
    have q1 := hR0 i x (hN hx); have q2 := hR1 i x (hN hx)
    have q3 := hle i x (hN hx)
    rw [hg i x (hN hx)] at q3
    calc (om i y₀ + 0.001) * R i x ≤ (om i x + 0.002) * R i x := by
          have := hos y₀ hy₀ x hx
          exact mul_le_mul_of_nonneg_right (by linarith) q1
      _ ≤ _ := by linarith
  rcases hm i with hm | hm
  · refine VB.of_dom (K := fun x => (om i y₀ + 0.001) * R i x + K i x) (by norm_num)
      (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · refine (hprod x hx y hy hxy).trans (le_of_eq ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr (hm (hN hx) (hN hy) hxy))]; ring
    · have := hsm x hx y hy hxy
      have := hbig y hy
      have : 0 ≤ (om i y₀ + 0.001) * R i x := mul_nonneg (by linarith) (hR0 i x (hN hx))
      linarith
  · refine VB.of_dom (K := fun x => -((om i y₀ + 0.001) * R i x) + K i x) (by norm_num)
      (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · refine (hprod x hx y hy hxy).trans (le_of_eq ?_)
      rw [abs_of_nonpos (sub_nonpos.mpr (hm (hN hx) (hN hy) hxy))]; ring
    · have := hsm x hx y hy hxy
      have := hbig x hx
      have : 0 ≤ (om i y₀ + 0.001) * R i y := mul_nonneg (by linarith) (hR0 i y (hN hy))
      linarith

/-! ### Away from the critical point -/

section away

variable {D : Idx w t₀ cs cm → Set ℝ}

lemma reg_RR (W : IsOmega w) (hcm : 0 < cm) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A)
    (hD : ∀ i, D i ⊆ A) (hd : Reg ee D fun _ t => 1 / Dt w t) :
    Reg ee D fun i t => RR w i.c i.b t := by
  have h1 := (reg_uu W he hA hD).exp.cmul (a := fun i : Idx w t₀ cs cm => i.c) (M := 1) fun i => i.c_abs
  have h2 := (Reg.const (e := ee) (D := D) (a := fun _ => 1) (M := 1) (by simp)).add
    (hd.cmul (a := fun i : Idx w t₀ cs cm => L (kap w * i.c)) (M := w + 1 / w + L cm) fun i => by
      rw [L_mul (kap_pos W) i.sub.hc, L_kap W]
      have := one_div_pos.mpr W.pos
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos ?_)) (i.Lc hcm).2)
      linarith [W.pos])
  refine ((h1.mul h2).sub (hd.cmul (a := fun i : Idx w t₀ cs cm => i.b) (M := 1)
    fun i => i.b_abs)).congr fun i t ht => ?_
  have h3 := (hA.sub W) t (hD i ht)
  have h4 : t ≠ 1 / w := by
    rcases hA with rfl | rfl
    · exact (hD i ht).2.ne
    · exact ne_of_gt (hD i ht)
  have := (Dt_pos W h3 h4).ne'
  unfold RR tau Lam; field_simp; ring

/-- `1/D` is regular where `D` is bounded away from `0`. -/
lemma reg_d (W : IsOmega w) (he : Ctl ee D) {A : Set ℝ} (hA : Side w A) {A' : Set ℝ} (hA' : A' ⊆ A)
    {p : ℝ} (hp : 0 < p) (hs : A' = Ioi p ∨ ∃ q > p, A' = Ioo p q) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : ∀ t ∈ A', δ ≤ Dt w t) (hD : ∀ i, D i ⊆ A') : Reg ee D fun _ t => 1 / Dt w t := by
  have h1 := hA.sub W
  refine Reg.base he hp hs (M := 1 / δ) ?_ ?_ ?_ hD
  · exact continuousOn_const.div (fun t ht =>
      (hasDerivAt_Dt (h1 t (hA' ht))).continuousAt.continuousWithinAt)
      fun t ht => (hδ.trans_le (hδ' t ht)).ne'
  · rcases hA with rfl | rfl
    · refine Or.inl fun x hx y hy hxy => one_div_le_one_div_of_le (hδ.trans_le (hδ' y hy)) ?_
      exact Dt_anti W ⟨(hA' hx).1, (hA' hx).2.le⟩ ⟨(hA' hy).1, (hA' hy).2.le⟩ hxy
    · refine Or.inr fun x hx y hy hxy => one_div_le_one_div_of_le (hδ.trans_le (hδ' x hx)) ?_
      exact Dt_mono W (mem_Ici.mpr (le_of_lt (hA' hx))) (mem_Ici.mpr (le_of_lt (hA' hy))) hxy
  · intro t ht
    have := hδ.trans_le (hδ' t ht)
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hδ (hδ' t ht)

end away

/-! ### The left branch -/

/-- The regular factor on `(1, t*)`. -/
def omL (w c b t : ℝ) : ℝ :=
  √(BL w t) * (Om c b (fun t => 1 + L c * (Mt t)⁻¹) t * (1 / t) ^ 2 * (1 - uu c t * Lam w c t)⁻¹)

lemma gR_left (i : Idx w t₀ cs cm) (hcm : 0 < cm) (ht : t ∈ OL i) :
    gR w i.c i.b t = √(RR w i.c i.b t) * omL w i.c i.b t := by
  have W := i.sub.W
  have hM := Mt_ge W ht.1
  have hD := Dt_pos W ht.1 ht.2.1.ne
  have hr := rr_neg W ht.1 ht.2.1
  have hL := (i.Lc hcm).1
  have ht0 : 0 < t := by linarith [ht.1]
  have h0 : 0 ≤ (Mt t)⁻¹ := inv_nonneg.mpr (by linarith)
  refine gR_factor i ht.1 ht.2.1.ne ht.2.2.le (by positivity) (by positivity) ?_ ?_
  · unfold BL; positivity
  · rw [Lam_eq W i.sub.hc]
    unfold BL
    have h1 : Mt t ≠ 0 := by linarith
    have h2 : rr t ≠ 0 := hr.ne
    have h3 : 1 + L i.c * (Mt t)⁻¹ = (L i.c + Mt t) / Mt t := by field_simp; ring
    rw [h3]
    field_simp

lemma ctl_OL : Ctl ee (OL : Idx w t₀ cs cm → Set ℝ) :=
  ctl_ee fun i _ ht => (i.sub.H.b_lt_one.trans ht.1).le

lemma ctl_OR : Ctl ee (OR : Idx w t₀ cs cm → Set ℝ) :=
  ctl_ee fun i _ ht => (i.sub.H.b_lt_one.trans (one_lt_OR i ht)).le

lemma one_le_Y {i : Idx w t₀ cs cm} (hcm : 0 < cm) (ht : 1 < t) : 1 ≤ 1 + L i.c * (Mt t)⁻¹ := by
  have := Mt_ge i.sub.W ht
  have := (i.Lc hcm).1
  have : 0 ≤ (Mt t)⁻¹ := inv_nonneg.mpr (by linarith)
  have : 0 ≤ L i.c * (Mt t)⁻¹ := by positivity
  linarith

lemma reg_omL (W : IsOmega w) (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    Reg ee (OL : Idx w t₀ cs cm → Set ℝ) fun i t => omL w i.c i.b t := by
  have he := ctl_OL (w := w) (t₀ := t₀) (cs := cs) (cm := cm)
  have hA : Side w (Ioo 1 (1 / w)) := Or.inl rfl
  have hD : ∀ i : Idx w t₀ cs cm, OL i ⊆ Ioo 1 (1 / w) := fun i t ht => ⟨ht.1, ht.2.1⟩
  have h1 : Reg ee (OL : Idx w t₀ cs cm → Set ℝ) fun _ => BL w := by
    refine Reg.base he one_pos (Or.inr ⟨_, one_lt_winv W, rfl⟩) ?_ (Or.inl (BL_mono W)) (BL_bdd W) hD
    exact fun t ht => (hasDerivAt_BL ht.1 (rr_neg W ht.1 ht.2).ne (by linarith [Mt_ge W ht.1])
      (Dt_pos W ht.1 ht.2.ne).ne').continuousAt.continuousWithinAt
  have h2 := h1.sqrt_mono (fun i t ht => by
    have := Dt_nonneg W ht.1; have := Mt_ge W ht.1; unfold BL; positivity)
    fun i => Or.inl ((BL_mono W).mono (hD i))
  have h3 := reg_Om W hcm hbm hb he hA hD (Y := fun i t => 1 + L i.c * (Mt t)⁻¹)
    ((Reg.const (a := fun _ => 1) (M := 1) (by simp)).add ((reg_m W he hA hD).cmul
      (a := fun i : Idx w t₀ cs cm => L i.c) fun i => (i.Lc hcm).2))
    fun i t ht => one_le_Y hcm ht.1
  have h4 := reg_z he one_pos fun i t (ht : t ∈ OL i) => ht.1
  exact (h2.mul ((h3.mul (h4.mul h4)).mul (reg_q W hcm he hA hD))).congr fun i t _ => by
    unfold omL; ring

lemma omL_nonneg (i : Idx w t₀ cs cm) (ht : t ∈ OL i) : 0 ≤ omL w i.c i.b t := by
  have := i.uL ht.1
  have : 0 ≤ (1 - uu i.c t * Lam w i.c t)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold omL Om; positivity

theorem fine_left (W : IsOmega w) (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    ∃ ρ > 0, ∀ i : Idx w t₀ cs cm, FineE (ee i) (gR w i.c i.b) (OL i) 0.995 ρ := by
  have hw := winv_lo W; have hw' := winv_hi W
  have hom := reg_omL W hcm hbm hb
  have hRm : ∀ i : Idx w t₀ cs cm, AntitoneOn (fun t => √(RR w i.c i.b t)) (OL i) := fun i x hx y hy hxy =>
    sqrt_le_sqrt (RR_mono i hy.1 hx.1 (Dt_pos W hy.1 hy.2.1.ne)
      (Dt_anti W ⟨hx.1, hx.2.1.le⟩ ⟨hy.1, hy.2.1.le⟩ hxy))
  have hR0 : ∀ i : Idx w t₀ cs cm, ∀ t ∈ OL i, 0 ≤ RR w i.c i.b t := fun i t ht =>
    div_nonneg (by linarith [ht.2.2]) (Dt_nonneg W ht.1)
  have hR1 : ∀ i : Idx w t₀ cs cm, ∀ t ∈ OL i, √(RR w i.c i.b t) ≤ 1 := fun i t ht =>
    (sqrt_le_sqrt (RR_le_one i ht.1 ht.2.1.ne)).trans sqrt_one.le
  obtain ⟨ρ₁, hρ₁, n1⟩ := near_fine (D := fun i : Idx w t₀ cs cm => OL i ∩ Ici 1.76)
    (R := fun i t => √(RR w i.c i.b t)) (om := fun i t => omL w i.c i.b t)
    (g := fun i => gR w i.c i.b) (hom.mono fun i => inter_subset_left)
    (fun i t ht => omL_nonneg i ht.1) (fun i t _ => sqrt_nonneg _) (fun i t ht => hR1 i t ht.1)
    (fun i t ht => gR_left i hcm ht.1) (fun i => Or.inr ((hRm i).mono inter_subset_left))
    (fun i t ht => gR_le_near i ht.2 (by linarith [ht.1.2.1]) ht.1.2.1.ne ht.1.2.2)
  -- away from the critical point
  have hA : Side w (Ioo 1 (1 / w)) := Or.inl rfl
  have hreg : Reg ee (fun i : Idx w t₀ cs cm => OL i ∩ Iic 1.76) fun i => gR w i.c i.b := by
    have he := (ctl_OL (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono
      (D' := fun i => OL i ∩ Iic 1.76) fun i => inter_subset_left
    have hDA : ∀ i : Idx w t₀ cs cm, OL i ∩ Iic 1.76 ⊆ Ioo 1 (1 / w) := fun i t ht => ⟨ht.1.1, ht.1.2.1⟩
    have h1 : (1.761 : ℝ) ∈ Ioo 1 (1 / w) := ⟨by norm_num, by linarith⟩
    have hd := reg_d W he hA (A' := Ioo 1 1.761) (Ioo_subset_Ioo_right h1.2.le) one_pos
      (Or.inr ⟨_, h1.1, rfl⟩) (Dt_pos W h1.1 h1.2.ne)
      (fun t ht => Dt_anti W ⟨ht.1, (ht.2.trans h1.2).le⟩ ⟨h1.1, h1.2.le⟩ ht.2.le)
      (fun i t ht => ⟨ht.1.1, by have := mem_Iic.mp ht.2; linarith⟩)
    have h2 := (reg_RR W hcm he hA hDA hd).sqrt_mono (fun i t ht => hR0 i t ht.1) fun i =>
      Or.inr fun x hx y hy hxy => RR_mono i hy.1.1 hx.1.1 (Dt_pos W hy.1.1 hy.1.2.1.ne)
        (Dt_anti W ⟨hx.1.1, hx.1.2.1.le⟩ ⟨hy.1.1, hy.1.2.1.le⟩ hxy)
    exact (h2.mul (hom.mono fun i => inter_subset_left)).congr fun i t ht => gR_left i hcm ht.1
  obtain ⟨ρ₂, hρ₂, n2⟩ := Reg.vb hreg (show (0 : ℝ) < 0.002 by norm_num)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun i => ?_⟩
  have := FineE.glue (OL_ord i) (i.mono_e.mono fun t ht => (i.sub.H.b_lt_one.trans ht.1).le)
    (k := 1.76) (ε := 0.002) (by norm_num) (Or.inr ⟨rfl, rfl⟩)
    ((n1 i).mono le_rfl (min_le_left _ _)) (by norm_num)
    (fun N hN hd => n2 i N hN fun x hx y hy hxy => (hd x hx y hy hxy).trans (min_le_right _ _))
    fun t ht => (gR_le i ht.1.1 ht.1.2.1.ne ht.1.2.2).trans (by norm_num)
  exact this.mono (by norm_num) le_rfl

/-! ### The right branch -/

/-- The regular factors on `(t*, ∞)`. -/
def omR (w c b t : ℝ) : ℝ :=
  √(BR w t) * (Om c b (Lam w c) t * 1 * (1 - uu c t * Lam w c t)⁻¹)
def omI (w c b t : ℝ) : ℝ :=
  √(BI w t) * (Om c b (fun t => 1 + L c * (Mt t)⁻¹) t * 1 * (1 - uu c t * Lam w c t)⁻¹)

lemma gR_right (i : Idx w t₀ cs cm) (ht : t ∈ OR i) :
    gR w i.c i.b t = √(RR w i.c i.b t) * omR w i.c i.b t := by
  have W := i.sub.W
  have h1 := one_lt_OR i ht
  have hD := Dt_pos W h1 ht.1.ne'
  have hr := rr_pos W ht.1
  have hL := i.Lam_ge h1
  have ht0 : 0 < t := by linarith
  refine gR_factor i h1 ht.1.ne' ht.2.le (by positivity) (by linarith) ?_ ?_
  · unfold BR; positivity
  · unfold BR; field_simp

lemma gR_far (i : Idx w t₀ cs cm) (hcm : 0 < cm) (ht : t ∈ OR i) :
    gR w i.c i.b t = √(RR w i.c i.b t) * omI w i.c i.b t := by
  have W := i.sub.W
  have h1 := one_lt_OR i ht
  have hM := Mt_ge W h1
  have hD := Dt_pos W h1 ht.1.ne'
  have hr := rr_pos W ht.1
  have hL := (i.Lc hcm).1
  have ht0 : 0 < t := by linarith
  have h0 : 0 ≤ (Mt t)⁻¹ := inv_nonneg.mpr (by linarith)
  refine gR_factor i h1 ht.1.ne' ht.2.le (by positivity) (by positivity) ?_ ?_
  · unfold BI; positivity
  · rw [Lam_eq W i.sub.hc]
    unfold BI
    have h1 : Mt t ≠ 0 := by linarith
    have h3 : 1 + L i.c * (Mt t)⁻¹ = (L i.c + Mt t) / Mt t := by field_simp; ring
    rw [h3]
    field_simp

lemma reg_omR (W : IsOmega w) (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Iic 7) fun i t => omR w i.c i.b t := by
  have he := (ctl_OR (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono
    (D' := fun i => OR i ∩ Iic 7) fun i => inter_subset_left
  have h0 := one_lt_winv W
  have hA : Side w (Ioi (1 / w)) := Or.inr rfl
  have hD : ∀ i : Idx w t₀ cs cm, OR i ∩ Iic 7 ⊆ Ioi (1 / w) := fun i t ht => ht.1.1
  have h1 : Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Iic 7) fun _ => BR w := by
    refine Reg.base he (one_div_pos.mpr W.pos) (Or.inl rfl) ?_ (Or.inr (BR_anti W)) (BR_bdd W) hD
    exact fun t ht => (hasDerivAt_BR (h0.trans ht) (rr_pos W ht).ne'
      (Dt_pos W (h0.trans ht) (ne_of_gt ht)).ne').continuousAt.continuousWithinAt
  have h2 := h1.sqrt_mono (fun i t ht => by
    have := Dt_nonneg W (h0.trans ht.1.1); unfold BR; positivity)
    fun i => Or.inr ((BR_anti W).mono (hD i))
  have hMr : Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Iic 7) fun _ => Mt := by
    refine Reg.base he (one_div_pos.mpr W.pos) (Or.inr ⟨8, by linarith [winv_hi W], rfl⟩)
      (M := 9) ?_ (Or.inl ((Mt_mono W).mono Ioo_subset_Ioi_self)) ?_
      fun i t ht => ⟨ht.1.1, by have := mem_Iic.mp ht.2; linarith⟩
    · exact fun t ht => (hasDerivAt_Mt (h0.trans ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      have h3 := Mt_ge W (h0.trans ht.1)
      rw [abs_of_nonneg (by linarith)]
      have h4 : w ≤ log t := by
        rw [← log_winv W]; exact log_le_log (one_div_pos.mpr W.pos) ht.1.le
      have h5 := log_le_log W.pos h4
      rw [W.log_eq] at h5
      unfold Mt; linarith [ht.2, W.lt_one]
  have hLam : Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Iic 7) fun i t => Lam w i.c t :=
    ((Reg.const (a := fun i : Idx w t₀ cs cm => L i.c) (M := L cm) fun i => (i.Lc hcm).2).add
      hMr).congr fun i t _ => Lam_eq W i.sub.hc t
  have h3 := reg_Om W hcm hbm hb he hA hD hLam
    fun i t ht => by linarith [i.Lam_ge (h0.trans ht.1.1)]
  exact (h2.mul (h3.mul (reg_q W hcm he hA hD))).congr fun i t _ => by
    unfold omR; ring

lemma reg_omI (W : IsOmega w) (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Ici 7) fun i t => omI w i.c i.b t := by
  have he := (ctl_OR (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono
    (D' := fun i => OR i ∩ Ici 7) fun i => inter_subset_left
  have h0 := one_lt_winv W
  have hw' := winv_hi W
  have hA : Side w (Ioi (1 / w)) := Or.inr rfl
  have hD : ∀ i : Idx w t₀ cs cm, OR i ∩ Ici 7 ⊆ Ioi (1 / w) := fun i t ht => ht.1.1
  have hD6 : ∀ i : Idx w t₀ cs cm, OR i ∩ Ici 7 ⊆ Ioi 6 := fun i t ht => by
    have : (7 : ℝ) ≤ t := ht.2
    exact mem_Ioi.mpr (by linarith)
  have h1 : Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Ici 7) fun _ => BI w := by
    refine Reg.base he (p := 6) (by norm_num) (Or.inl rfl) ?_ (Or.inl (BI_mono W)) (BI_bdd W) hD6
    intro t ht
    have ht' : 1 / w < t := by linarith [mem_Ioi.mp ht]
    exact (hasDerivAt_BI (h0.trans ht') (rr_pos W ht').ne' (by linarith [Mt_ge W (h0.trans ht')])
      (Dt_pos W (h0.trans ht') (ne_of_gt ht')).ne').continuousAt.continuousWithinAt
  have h2 := h1.sqrt_mono (fun i t ht => by
    have := Dt_nonneg W (h0.trans ht.1.1); have := Mt_ge W (h0.trans ht.1.1); unfold BI; positivity)
    fun i => Or.inl ((BI_mono W).mono (hD6 i))
  have h3 := reg_Om W hcm hbm hb he hA hD (Y := fun i t => 1 + L i.c * (Mt t)⁻¹)
    ((Reg.const (a := fun _ => 1) (M := 1) (by simp)).add ((reg_m W he hA hD).cmul
      (a := fun i : Idx w t₀ cs cm => L i.c) fun i => (i.Lc hcm).2))
    fun i t ht => one_le_Y hcm (h0.trans ht.1.1)
  exact (h2.mul (h3.mul (reg_q W hcm he hA hD))).congr fun i t _ => by
    unfold omI; ring

lemma omR_nonneg (i : Idx w t₀ cs cm) (ht : t ∈ OR i) : 0 ≤ omR w i.c i.b t := by
  have := i.uL (one_lt_OR i ht)
  have : 0 ≤ (1 - uu i.c t * Lam w i.c t)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold omR Om; positivity

theorem fine_right (W : IsOmega w) (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1)
    (hb : ∀ i : Idx w t₀ cs cm, i.b ≤ bm) :
    ∃ ρ > 0, ∀ i : Idx w t₀ cs cm, FineE (ee i) (gR w i.c i.b) (OR i) 0.995 ρ := by
  have hw := winv_lo W; have hw' := winv_hi W
  have h0 := one_lt_winv W
  have hRR : ∀ i : Idx w t₀ cs cm, MonotoneOn (fun t => RR w i.c i.b t) (OR i) := fun i x hx y hy hxy =>
    RR_mono i (one_lt_OR i hx) (one_lt_OR i hy) (Dt_pos W (one_lt_OR i hx) hx.1.ne')
      (Dt_mono W hx.1.le hy.1.le hxy)
  have hRm : ∀ i : Idx w t₀ cs cm, MonotoneOn (fun t => √(RR w i.c i.b t)) (OR i) :=
    fun i x hx y hy hxy => sqrt_le_sqrt (hRR i hx hy hxy)
  have hR0 : ∀ i : Idx w t₀ cs cm, ∀ t ∈ OR i, 0 ≤ RR w i.c i.b t := fun i t ht =>
    div_nonneg (by linarith [ht.2]) (Dt_nonneg W (one_lt_OR i ht))
  have hR1 : ∀ i : Idx w t₀ cs cm, ∀ t ∈ OR i, √(RR w i.c i.b t) ≤ 1 := fun i t ht =>
    (sqrt_le_sqrt (RR_le_one i (one_lt_OR i ht) ht.1.ne')).trans sqrt_one.le
  have homR := reg_omR (t₀ := t₀) (cs := cs) W hcm hbm hb
  obtain ⟨ρ₁, hρ₁, n1⟩ := near_fine (D := fun i : Idx w t₀ cs cm => OR i ∩ Iic 1.766)
    (R := fun i t => √(RR w i.c i.b t)) (om := fun i t => omR w i.c i.b t)
    (g := fun i => gR w i.c i.b) (homR.mono fun i t ht => ⟨ht.1, by
      have := mem_Iic.mp ht.2; exact mem_Iic.mpr (by linarith)⟩)
    (fun i t ht => omR_nonneg i ht.1) (fun i t _ => sqrt_nonneg _) (fun i t ht => hR1 i t ht.1)
    (fun i t ht => gR_right i ht.1) (fun i => Or.inl ((hRm i).mono inter_subset_left))
    (fun i t ht => gR_le_near i (by linarith [ht.1.1]) ht.2 ht.1.1.ne' ht.1.2)
  -- away from the critical point
  have hA : Side w (Ioi (1 / w)) := Or.inr rfl
  have away : ∀ (D : Idx w t₀ cs cm → Set ℝ), (∀ i, D i ⊆ OR i) → (∀ i, D i ⊆ Ici 1.766) →
      Reg ee D fun i t => √(RR w i.c i.b t) := by
    intro D hD1 hD2
    have he := (ctl_OR (w := w) (t₀ := t₀) (cs := cs) (cm := cm)).mono hD1
    have h1 : (1.765 : ℝ) ∈ Ioi (1 / w) := mem_Ioi.mpr (by linarith)
    have hd := reg_d W he hA (A' := Ioi 1.765) (Ioi_subset_Ioi (le_of_lt h1)) (by norm_num)
      (Or.inl rfl) (Dt_pos W (by norm_num) (ne_of_gt h1))
      (fun t ht => Dt_mono W (mem_Ici.mpr (le_of_lt h1)) (mem_Ici.mpr (by
        have := mem_Ioi.mp ht; linarith)) (le_of_lt ht))
      (fun i t ht => mem_Ioi.mpr (by have := mem_Ici.mp (hD2 i ht); linarith))
    exact (reg_RR W hcm he hA (fun i t ht => (hD1 i ht).1) hd).sqrt_mono
      (fun i t ht => hR0 i t (hD1 i ht)) fun i => Or.inl ((hRR i).mono (hD1 i))
  have hreg : Reg ee (fun i : Idx w t₀ cs cm => OR i ∩ Ici 1.766) fun i => gR w i.c i.b := by
    refine Reg.glue (fun i => (OR_ord i).inter ordConnected_Ici)
      (fun i => i.mono_e.mono fun t ht => (i.sub.H.b_lt_one.trans (one_lt_OR i ht.1)).le) 7 ?_ ?_
    · refine ((away (fun i => OR i ∩ Ici 1.766 ∩ Iic 7) (fun i t ht => ht.1.1) fun i t ht => ht.1.2).mul
        (homR.mono (D' := fun i => OR i ∩ Ici 1.766 ∩ Iic 7) fun i t ht => ⟨ht.1.1, ht.2⟩)).congr
        fun i t ht => gR_right i ht.1.1
    · refine ((away (fun i => OR i ∩ Ici 1.766 ∩ Ici 7) (fun i t ht => ht.1.1) fun i t ht => ht.1.2).mul
        ((reg_omI (t₀ := t₀) (cs := cs) W hcm hbm hb).mono (D' := fun i => OR i ∩ Ici 1.766 ∩ Ici 7)
          fun i t ht => ⟨ht.1.1, ht.2⟩)).congr
        fun i t ht => gR_far i hcm ht.1.1
  obtain ⟨ρ₂, hρ₂, n2⟩ := Reg.vb hreg (show (0 : ℝ) < 0.002 by norm_num)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun i => ?_⟩
  have := FineE.glue (OR_ord i)
    (i.mono_e.mono fun t ht => (i.sub.H.b_lt_one.trans (one_lt_OR i ht)).le)
    (k := 1.766) (ε := 0.002) (by norm_num) (Or.inl ⟨rfl, rfl⟩)
    ((n1 i).mono le_rfl (min_le_left _ _)) (by norm_num)
    (fun N hN hd => n2 i N hN fun x hx y hy hxy => (hd x hx y hy hxy).trans (min_le_right _ _))
    fun t ht => (gR_le i (one_lt_OR i ht.1) ht.1.1.ne' ht.1.2).trans (by norm_num)
  exact this.mono (by norm_num) le_rfl

end Crisis
