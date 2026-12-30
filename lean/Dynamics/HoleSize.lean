module

public import Dynamics.Orbits

/-!
# The length of the hole has the exact order `√(c* - c)`
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-! ### `b - β` has the exact order `c* - c` -/

lemma beta_diff_lower (W : IsOmega w) (N : CrisisNum cs) (hc : 0 < c) (hle : c ≤ cs) :
    2 * (cs - c) ≤ beta w cs - beta w c := by
  have hk := kap_pos W
  have hcs : 0 < cs := hc.trans_le hle
  have hL : 3.9 ≤ L (kap w * cs) := by
    rw [L_mul hk hcs, L_kap W]; linarith [m_lo W, (L_cs N).1]
  have h1 : c * (L (kap w * c) - L (kap w * cs)) ≤ cs - c := by
    rw [L_mul hk hc, L_mul hk hcs]
    have h2 := log_le_sub_one_of_pos (div_pos hcs hc)
    rw [log_div hcs.ne' hc.ne'] at h2
    have h3 : c * (cs / c - 1) = cs - c := by field_simp
    have h4 : L (kap w) + L c - (L (kap w) + L cs) = log cs - log c := by unfold L; ring
    rw [h4, ← h3]; gcongr
  have h5 : c * L (kap w * c) + 2 * (cs - c) ≤ cs * L (kap w * cs) := by nlinarith
  have h6 : 1 ≤ exp (kap w * c) := one_le_exp (by positivity)
  have h7 : exp (kap w * c) ≤ exp (kap w * cs) := exp_le_exp.mpr (by gcongr)
  have h8 : 0 ≤ cs * L (kap w * cs) := by positivity
  unfold beta
  calc 2 * (cs - c) ≤ 1 * (cs * L (kap w * cs) - c * L (kap w * c)) := by linarith
    _ ≤ exp (kap w * c) * (cs * L (kap w * cs) - c * L (kap w * c)) := by
        gcongr; nlinarith
    _ ≤ exp (kap w * cs) * (cs * L (kap w * cs)) - exp (kap w * c) * (c * L (kap w * c)) := by
        nlinarith [mul_le_mul_of_nonneg_right h7 h8]
    _ = _ := by ring

lemma beta_diff_upper (W : IsOmega w) (N : CrisisNum cs) (hc : cs / 2 ≤ c) (hle : c ≤ cs) :
    beta w cs - beta w c ≤ 20 * (cs - c) := by
  have hk := kap_pos W
  have hcs : 0 < cs := lt_trans (by norm_num) N.lo
  have hc0 : 0 < c := by linarith
  have hk1 := kap_hi W
  have hcs1 := N.hi
  have hL : L (kap w * c) ≤ 5 := by
    rw [L_mul hk hc0, L_kap W]
    have h1 : L c ≤ L cs + 1 := by
      have h2 := log_le_sub_one_of_pos (div_pos hcs hc0)
      rw [log_div hcs.ne' hc0.ne'] at h2
      have : cs / c ≤ 2 := by rw [div_le_iff₀ hc0]; linarith
      unfold L; linarith
    linarith [m_hi W, (L_cs N).2]
  have hL0 : 0 ≤ L (kap w * c) := by
    unfold L; have : log (kap w * c) ≤ 0 := log_nonpos (by positivity) (by nlinarith)
    linarith
  have hLs : L (kap w * cs) ≤ L (kap w * c) := neg_le_neg (log_le_log (by positivity) (by gcongr))
  have he : exp (kap w * cs) ≤ 2 := by
    have : kap w * cs ≤ 1 / 2 := by nlinarith
    have h1 := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ kap w * cs) (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hd : exp (kap w * cs) - exp (kap w * c) ≤ 2 * (cs - c) := by
    have h1 := add_one_le_exp (kap w * c - kap w * cs)
    have h2 : exp (kap w * c) = exp (kap w * cs) * exp (kap w * c - kap w * cs) := by
      rw [← exp_add]; ring_nf
    have h3 := exp_pos (kap w * cs)
    calc exp (kap w * cs) - exp (kap w * c) =
          exp (kap w * cs) * (1 - exp (kap w * c - kap w * cs)) := by rw [h2]; ring
      _ ≤ exp (kap w * cs) * (kap w * (cs - c)) := by gcongr; linarith
      _ ≤ 2 * (1 * (cs - c)) := by
          have : 0 ≤ cs - c := by linarith
          gcongr; linarith
      _ = _ := by ring
  unfold beta
  have h1 : cs * exp (kap w * cs) * L (kap w * cs) ≤ cs * exp (kap w * cs) * L (kap w * c) := by gcongr
  have h2 : cs * exp (kap w * cs) - c * exp (kap w * c) ≤ 4 * (cs - c) := by
    have : cs * exp (kap w * cs) - c * exp (kap w * c) =
        (cs - c) * exp (kap w * cs) + c * (exp (kap w * cs) - exp (kap w * c)) := by ring
    rw [this]
    have a1 : (cs - c) * exp (kap w * cs) ≤ (cs - c) * 2 := by
      have : 0 ≤ cs - c := by linarith
      gcongr
    have a2 : c * (exp (kap w * cs) - exp (kap w * c)) ≤ 1 * (2 * (cs - c)) := by
      refine mul_le_mul (by linarith) hd ?_ zero_le_one
      exact sub_nonneg.mpr (exp_le_exp.mpr (by gcongr))
    linarith
  have h3 : (cs * exp (kap w * cs) - c * exp (kap w * c)) * L (kap w * c) ≤ 4 * (cs - c) * 5 := by
    have : 0 ≤ 4 * (cs - c) := by linarith
    gcongr
  nlinarith

/-- `b` moves at most linearly with `c`. -/
lemma b_diff (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    {as bs : ℝ} (Hs : IsCycle cs as bs) : ∃ K > 0, ∃ δ > 0, ∀ c a b, 0 < c → c ≤ cs → cs - c ≤ δ →
      IsCycle c a b → bs ≤ b ∧ b ≤ bs + K * (cs - c) := by
  have hcs0 := hcs.1
  have S : Sub w t₀ cs cs as bs := ⟨W, T0, hcs, C, hcs0, le_rfl, Hs⟩
  have hb1 := Hs.b_lt_one
  have hP := S.one_lt_PP_b
  set A := PP cs bs - 1 with hA
  have hA0 : 0 < A := by linarith
  have hbt := (Hs.around T0).2
  refine ⟨2 / (cs * A), by positivity, min (cs / 4) ((1 - bs) * (cs * A) / 4), by
    have : 0 < 1 - bs := by linarith
    positivity, fun c a b hc hle hδ H => ?_⟩
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδ2 := hδ.trans (min_le_right _ _)
  constructor
  · rcases hle.lt_or_eq with h | h
    · exact (H.anti T0 hc h Hs).le
    · subst h; exact (H.unique T0 hc Hs).2.ge
  rcases hle.eq_or_lt with h | h
  · subst h; rw [(H.unique T0 hc Hs).2]; simp
  set ε := cs - c with hε
  have hε0 : 0 < ε := by linarith
  set y := bs + 2 / (cs * A) * ε with hy
  have hy1 : y < 1 := by
    have : 2 / (cs * A) * ε ≤ (1 - bs) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hby : bs < y := by have : 0 < 2 / (cs * A) * ε := by positivity
                          linarith
  -- the second iterate at `c*` grows at least linearly
  have g1 : y + A * (y - bs) ≤ phi cs (phi cs y) := by
    have hm : MonotoneOn (fun s => phi cs (phi cs s) - PP cs bs * s) (Ico bs 1) := by
      have hd : ∀ s ∈ Ico bs 1, HasDerivAt (fun s => phi cs (phi cs s) - PP cs bs * s)
          (phi cs (phi cs s) * PP cs s / s - PP cs bs) s := fun s hs => by
        refine HasDerivAt.congr_deriv ((S.pt hs.1 hs.2).hasDerivAt_phi2.sub
          ((hasDerivAt_id s).const_mul (PP cs bs))) (by rw [mul_one])
      refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' := interior_subset hs
      have Q := S.pt hs'.1 hs'.2
      rw [(hd s hs').deriv]
      have h1 := S.PP_mono ⟨le_rfl, hb1⟩ hs' hs'.1
      have h2 := S.le_phi2 hs'.1 hs'.2
      have h0 := Q.t_pos
      have h3 : PP cs s ≤ phi cs (phi cs s) * PP cs s / s := by
        rw [le_div_iff₀ h0, mul_comm]
        have : 0 ≤ PP cs s := by linarith
        gcongr
      linarith
    have h1 := hm ⟨le_rfl, hb1⟩ ⟨hby.le, hy1⟩ hby.le
    simp only [S.phi_phi_b] at h1
    have : A * (y - bs) = PP cs bs * y - PP cs bs * bs - (y - bs) := by rw [hA]; ring
    linarith
  have Q := S.pt hby.le hy1
  -- comparison of `c` and `c*`
  have g2 : c / cs * phi cs (phi cs y) ≤ phi c (phi c y) := by
    have hr := r_pos Q.t_pos hy1
    have h1 : phi c y < phi cs y := by unfold phi; gcongr
    have h2 : 0 < phi c y := mul_pos hc hr
    have h3 := r_strictAnti h2 h1 Q.U_lt
    have h4 : c / cs * phi cs (phi cs y) = c * r (phi cs y) := by
      change c / cs * (cs * r (phi cs y)) = _; field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3.le hc.le
  have g3 : y ≤ phi c (phi c y) := by
    refine le_trans ?_ g2
    have h1 : A * (y - bs) = 2 / cs * ε := by rw [hy]; field_simp; ring
    rw [h1] at g1
    have h2 : c / cs * (y + 2 / cs * ε) ≤ c / cs * phi cs (phi cs y) := by gcongr
    refine le_trans ?_ h2
    have h3 : c = cs - ε := by rw [hε]; ring
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ hcs0]
    have h4 : (cs - ε) * (y + 2 / cs * ε) - y * cs = ε * (2 - y - 2 * ε / cs) := by
      field_simp; ring
    have h5 : 2 * ε / cs ≤ 1 := by rw [div_le_one hcs0]; linarith
    have : 0 ≤ ε * (2 - y - 2 * ε / cs) := mul_nonneg hε0.le (by linarith)
    linarith
  -- a zero of `F` below `y`
  have g4 : 0 ≤ F c y := by
    rw [F_eq]
    exact mul_nonneg (r_pos Q.t_pos hy1).le (sub_nonneg.mpr g3)
  have hc1 : c < c1 t₀ := h.trans hcs.2
  obtain ⟨z, hz, ez⟩ := intermediate_value_Icc (hbt.trans hby).le
    (continuousOn_F c (T0.pos)) (show (0 : ℝ) ∈ Icc (F c t₀) (F c y) from ⟨(F_t0_neg T0 hc hc1).le, g4⟩)
  have hz0 : t₀ < z := lt_of_le_of_ne hz.1 fun e => by
    rw [← e] at ez; exact (F_t0_neg T0 hc hc1).ne ez
  have hz1 := hz.2.trans_lt hy1
  have H' := isCycle_of_zero T0 hc hz0 hz1 (mul_r_lt T0 hc hc1.le hz0 hz1) ez
  rw [(H.unique T0 hc H').2]
  exact hz.2

/-! ### From `b - β` to the length of the hole -/

lemma rr_lip (h1 : 1.5 ≤ a) (hab : a ≤ b) : b - a ≤ rr b - rr a ∧ rr b - rr a ≤ 6 * (b - a) := by
  have hl15 : 0.405 ≤ log 1.5 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := exp_le_of_check (405 / 1000) 1 8 (15 / 10) (by decide +kernel)
    push_cast at this; norm_num at this ⊢; linarith
  have hd : ∀ s ∈ Ici (1.5 : ℝ), HasDerivAt rr (1 + (1 / log s) ^ 2 / s) s := fun s hs =>
    hasDerivAt_rr' (by have : (1.5 : ℝ) ≤ s := hs
                       linarith)
  have hb : ∀ s ∈ Ici (1.5 : ℝ), 1 ≤ 1 + (1 / log s) ^ 2 / s ∧ 1 + (1 / log s) ^ 2 / s ≤ 6 := by
    intro s hs
    have hs' : (1.5 : ℝ) ≤ s := hs
    have h2 : 0.405 ≤ log s := hl15.trans (log_le_log (by norm_num) hs')
    have h3 : 1 / log s ≤ 1 / 0.405 := by gcongr
    have h4 : 0 < 1 / log s := by positivity
    have h5 : (1 / log s) ^ 2 / s ≤ (1 / 0.405) ^ 2 / 1.5 := by gcongr
    constructor
    · have : 0 ≤ (1 / log s) ^ 2 / s := by positivity
      linarith
    · norm_num at h5 ⊢; linarith
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope rr _ hab
    (fun u hu => (hd u (h1.trans hu.1)).continuousAt.continuousWithinAt)
    fun u hu => hd u (h1.trans hu.1.le)
  have h3 := hb ξ (h1.trans hξ.1.le)
  have h4 : 0 < b - a := by linarith
  rw [eq_div_iff h4.ne'] at e
  rw [← e]
  constructor
  · nlinarith [h3.1]
  · nlinarith [h3.2]

/-- Quadratic lower bound for `D` near `t*`. -/
lemma D_quad (W : IsOmega w) (h1 : 1.5 ≤ t) (h2 : t ≤ 3) : (t - 1 / w) ^ 2 ≤ 6 * Dt w t := by
  have hw := winv_lo W; have hw' := winv_hi W
  have hd : ∀ s ∈ Icc (1.5 : ℝ) 3, HasDerivAt (fun s => 6 * Dt w s - (s - 1 / w) ^ 2)
      (6 * (rr s / s) - 2 * (s - 1 / w)) s := fun s hs => by
    have hs1 : 1 < s := by linarith [hs.1]
    refine HasDerivAt.congr_deriv (((hasDerivAt_Dt hs1).const_mul 6).sub
      (((hasDerivAt_id s).sub_const (1 / w)).pow 2)) ?_
    simp only [id]; push_cast; ring
  have hc := rr_crit W
  rcases le_total (1 / w) t with h | h
  · have hm : MonotoneOn (fun s => 6 * Dt w s - (s - 1 / w) ^ 2) (Icc (1 / w) 3) := by
      have hsub : Icc (1 / w) 3 ⊆ Icc (1.5 : ℝ) 3 := Icc_subset_Icc_left (by linarith)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' := interior_subset hs
      rw [(hd s (hsub hs')).deriv]
      have h3 := (rr_lip (by linarith) hs'.1).1
      rw [hc] at h3
      have h4 : 0 < s := by linarith [hs'.1]
      have h5 : (s - 1 / w) / 3 ≤ rr s / s := by
        have := hs'.1
        exact div_le_div₀ (by linarith) (by linarith) h4 hs'.2
      linarith
    have := hm ⟨le_rfl, by linarith⟩ ⟨h, h2⟩ h
    simp only [Dt_crit W, sub_self] at this; linarith
  · have hm : AntitoneOn (fun s => 6 * Dt w s - (s - 1 / w) ^ 2) (Icc 1.5 (1 / w)) := by
      have hsub : Icc 1.5 (1 / w) ⊆ Icc (1.5 : ℝ) 3 := Icc_subset_Icc_right (by linarith)
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' := interior_subset hs
      rw [(hd s (hsub hs')).deriv]
      have h3 := (rr_lip hs'.1 hs'.2).1
      rw [hc] at h3
      have h4 : 0 < s := by linarith [hs'.1]
      have h5 : (1 / w - s) / 3 ≤ -rr s / s := by
        have := hs'.2
        exact div_le_div₀ (by linarith) (by linarith) h4 (by linarith)
      have h6 : -rr s / s = -(rr s / s) := by ring
      linarith
    have := hm ⟨h1, h⟩ ⟨by linarith, le_rfl⟩ h
    simp only [Dt_crit W, sub_self] at this; linarith

/-- `τ - β` is comparable with `D`. -/
lemma tau_beta (i : Idx w t₀ cs cm) (ht : 1 < t) :
    0.9 * i.c * Dt w t ≤ tau w i.c t - beta w i.c ∧ tau w i.c t - beta w i.c ≤ Dt w t := by
  have W := i.sub.W
  have hc := i.sub.hc
  have hk := kap_pos W
  have hD := Dt_nonneg W ht
  set v := kap w * i.c with hv
  have hv0 : 0 < v := mul_pos hk hc
  set l := L v with hl
  have hlam := i.sub.lam0
  have hl2 : 3.9 ≤ l := by linarith [hlam.1]
  constructor
  · have hd : ∀ d ∈ Ici (0 : ℝ), HasDerivAt (fun d => TD w i.c d - 0.9 * i.c * d)
        (i.c * exp (v * exp (-d)) * (1 - v * exp (-d) * (l + d)) - 0.9 * i.c) d := by
      intro d _
      have h1 : HasDerivAt (fun d => exp (-d)) (-exp (-d)) d := by
        simpa using (hasDerivAt_neg d).exp
      refine HasDerivAt.congr_deriv ((((h1.const_mul v).exp.const_mul i.c).mul
        ((hasDerivAt_id d).const_add l)).sub ((hasDerivAt_id d).const_mul (0.9 * i.c))) ?_
      simp only [id]; ring
    have hm : MonotoneOn (fun d => TD w i.c d - 0.9 * i.c * d) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' : 0 ≤ s := interior_subset hs
      rw [(hd s hs').deriv]
      have h1 := exp_neg_mul_le (show 1 ≤ l by linarith) hs'
      have h2 : v * exp (-s) * (l + s) ≤ 0.1 := by
        have h3 := (i.sub.worst (le_refl 0)).1
        calc v * exp (-s) * (l + s) = v * (exp (-s) * (l + s)) := by ring
          _ ≤ v * l := by gcongr
          _ ≤ 0.1 := by linarith
      have h3 : 1 ≤ exp (v * exp (-s)) := one_le_exp (by positivity)
      have h4 : i.c * 0.9 ≤ i.c * exp (v * exp (-s)) * (1 - v * exp (-s) * (l + s)) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hc.le
        calc (0.9 : ℝ) = 1 * 0.9 := by ring
          _ ≤ _ := mul_le_mul h3 (by linarith) (by norm_num) (by linarith)
      linarith
    have h1 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hD) hD
    have e0 : TD w i.c 0 = beta w i.c := by unfold TD beta; simp
    simp only [e0, mul_zero, sub_zero] at h1
    rw [tau_eq_TD W ht]; linarith
  · have h1 : tau w i.c t ≤ i.c * exp v * (l + Dt w t) := by
      have : uu i.c t ≤ v := by
        rw [uu_eq W ht]
        exact mul_le_of_le_one_right hv0.le (exp_le_one_iff.mpr (by linarith))
      unfold tau Lam; gcongr
    have h4 : i.c * exp v ≤ 1 := by
      have h5 : exp v ≤ 3 :=
        (exp_le_exp.mpr (by linarith : v ≤ 1)).trans (by linarith [exp_one_lt_d9])
      have h6 : i.c ≤ 0.21 := by linarith [i.sub.hle, i.sub.num.hi]
      calc i.c * exp v ≤ 0.21 * 3 := by gcongr
        _ ≤ 1 := by norm_num
    have h5 : i.c * exp v * Dt w t ≤ 1 * Dt w t := by gcongr
    have h6 : beta w i.c = i.c * exp v * l := rfl
    linarith [show i.c * exp v * (l + Dt w t) = i.c * exp v * l + i.c * exp v * Dt w t by ring]

set_option maxHeartbeats 1000000 in
/-- The length of the hole. -/
theorem hole_size (i : Idx w t₀ cs cm) (hcm : 0.1 ≤ i.c) {t₁ t₂ : ℝ} (h1 : 1 < t₁)
    (h1' : t₁ ≤ 1 / w) (h2 : 1 / w ≤ t₂) (e1 : tau w i.c t₁ = i.b) (e2 : tau w i.c t₂ = i.b)
    (hδ : i.b - beta w i.c ≤ 0.005) :
    0.02 * √(i.b - beta w i.c) ≤ eta i.b t₂ - eta i.b t₁ ∧
    eta i.b t₂ - eta i.b t₁ ≤ 40 * √(i.b - beta w i.c) ∧ 0.1 ≤ eta i.b t₁ ∧ eta i.b t₂ ≤ 0.9 := by
  have W := i.sub.W
  have hw := winv_lo W; have hw' := winv_hi W
  have h0 := one_lt_winv W
  have hb0 := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hb8 := i.sub.b_ge
  have ht2 : 1 < t₂ := h0.trans_le h2
  have hβ := i.sub.beta_le
  set δ := i.b - beta w i.c with hδdef
  have hδ0 : 0 ≤ δ := by linarith
  obtain ⟨a1, a2⟩ := tau_beta i h1
  obtain ⟨b1, b2⟩ := tau_beta i ht2
  rw [e1] at a1 a2; rw [e2] at b1 b2
  have hD1 := Dt_nonneg W h1; have hD2 := Dt_nonneg W ht2
  have a1' : Dt w t₁ ≤ 12 * δ := by nlinarith
  have b1' : Dt w t₂ ≤ 12 * δ := by nlinarith
  -- both points are in `[1.5, 3]`
  have c1 : 1.5 ≤ t₁ := by
    by_contra hcon
    push Not at hcon
    have h3 := Dt_anti W ⟨h1, h1'⟩ (⟨by norm_num, by linarith⟩ : (1.5 : ℝ) ∈ Ioc 1 (1 / w)) hcon.le
    have h4 : 0.07 ≤ Dt w 1.5 := by
      have h5 : log 1.5 ≤ 0.4055 := by
        rw [log_le_iff_le_exp (by norm_num)]
        have := exp_ge_of_check (4055 / 10000) 1 8 (15 / 10) (by decide +kernel)
        push_cast at this; norm_num at this ⊢; linarith
      have h6 : log (log 1.5) ≤ -0.9025 := by
        have h7 : 0 < log 1.5 := log_pos (by norm_num)
        rw [log_le_iff_le_exp h7]
        refine h5.trans ?_
        rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
        have := exp_le_of_check (9025 / 10000) 4 10 (24659 / 10000) (by decide +kernel)
        push_cast at this; norm_num at this ⊢; linarith
      unfold Dt; linarith [m_hi W]
    linarith
  have c2 : t₂ ≤ 3 := by
    by_contra hcon
    push Not at hcon
    have h3 := Dt_mono W (mem_Ici.mpr (by linarith : 1 / w ≤ 3)) (mem_Ici.mpr h2) hcon.le
    have h4 : 0.5 ≤ Dt w 3 := by
      have h5 := log_three_lt
      have h6 := log_le_sub_one_of_pos (show 0 < log 3 by linarith [one_lt_log_three])
      unfold Dt; linarith [m_hi W]
    linarith
  -- distances from `t*`
  have q1 := D_quad W c1 (by linarith)
  have q2 := D_quad W (by linarith) c2
  have s0 := sq_sqrt hδ0
  have sn := sqrt_nonneg δ
  have u1 : 1 / w - t₁ ≤ 9 * √δ := by
    by_contra hcon; push Not at hcon
    nlinarith
  have u2 : t₂ - 1 / w ≤ 9 * √δ := by
    by_contra hcon; push Not at hcon
    nlinarith
  have l2 : 0.3 * √δ ≤ t₂ - 1 / w := by
    have h3 := sq_ge_right W h2 (κ := 3.5) fun s hs => by
      have : 0 ≤ 2 / log s ^ 2 := by positivity
      linarith [hs.1]
    have h4 := (rr_lip (by linarith) h2).2
    have h4' := (rr_lip (by linarith) h2).1
    rw [rr_crit W, sub_zero] at h4 h4'
    by_contra hcon; push Not at hcon
    have h5 : rr t₂ ^ 2 ≤ (6 * (t₂ - 1 / w)) ^ 2 := by gcongr; linarith
    nlinarith
  have hbt1 : i.b ≤ t₁ := by linarith
  have hbt2 : i.b ≤ t₂ := by linarith
  have h12 : t₁ ≤ t₂ := h1'.trans h2
  have m1 := eta_mem hb0 hbt1; have m2 := eta_mem hb0 hbt2
  have sq1 := eta_sq hb0 hbt1; have sq2 := eta_sq hb0 hbt2
  have n1 : 0.5 ≤ eta i.b t₁ := by
    unfold eta; apply le_sqrt_of_sq_le
    have : i.b / t₁ ≤ 1 / 1.5 := by gcongr
    norm_num at this ⊢; linarith
  have n2 : eta i.b t₂ ≤ 0.9 := by
    unfold eta; rw [sqrt_le_left (by norm_num)]
    have : 0.8 / 3 ≤ i.b / t₂ := by gcongr; linarith
    norm_num at this ⊢; linarith
  have e3 : i.b * (1 / t₁ - 1 / t₂) = i.b * (t₂ - t₁) / (t₁ * t₂) := by field_simp
  refine ⟨?_, ?_, by linarith, n2⟩
  · refine le_trans ?_ (eta_gap i hbt1 h12)
    rw [e3, div_div, le_div_iff₀ (by positivity)]
    have h3 : t₁ * t₂ ≤ 1.77 * 3 := by gcongr; linarith
    have h4 : 0.8 * (0.3 * √δ) ≤ i.b * (t₂ - t₁) := by gcongr <;> linarith
    calc 0.02 * √δ * (t₁ * t₂ * 2) ≤ 0.02 * √δ * (1.77 * 3 * 2) := by gcongr
      _ ≤ 0.8 * (0.3 * √δ) := by linarith
      _ ≤ _ := h4
  · have h3 : (eta i.b t₂ - eta i.b t₁) * (eta i.b t₂ + eta i.b t₁) = i.b * (1 / t₁ - 1 / t₂) := by
      have : i.b * (1 / t₁ - 1 / t₂) = i.b / t₁ - i.b / t₂ := by ring
      rw [this]; nlinarith
    have h4 : i.b * (1 / t₁ - 1 / t₂) ≤ t₂ - t₁ := by
      rw [e3, div_le_iff₀ (by positivity)]
      have : 0 ≤ t₂ - t₁ := by linarith
      have : 1 ≤ t₁ * t₂ := one_le_mul_of_one_le_of_one_le h1.le ht2.le
      nlinarith
    have h5 : eta i.b t₁ ≤ eta i.b t₂ := by
      rcases h12.eq_or_lt with h | h
      · rw [h]
      · exact (eta_lt hb0 hbt1 h).le
    have h6 : (eta i.b t₂ - eta i.b t₁) * 0.5 ≤ t₂ - t₁ := by
      calc _ ≤ (eta i.b t₂ - eta i.b t₁) * (eta i.b t₂ + eta i.b t₁) := by
            have : 0 ≤ eta i.b t₂ - eta i.b t₁ := by linarith
            gcongr; linarith
        _ ≤ _ := by linarith
    linarith

end Crisis
