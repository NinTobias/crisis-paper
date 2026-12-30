module

public import Dynamics.Right

/-!
# Proposition 9 for `t > 1`
-/

@[expose] public section

open Real Set

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t : ℝ}

/-- `u = f(-t)` for `t > 1`. -/
def uu (c t : ℝ) : ℝ := c * exp (-t) * log t

/-- `Λ = ln (1/u)`, in the form `ln(1/κc) + D(t)`. -/
def Lam (w c t : ℝ) : ℝ := L (kap w * c) + Dt w t

/-- `τ = |T(x)|` for `x = -t`, `t > 1`. -/
def tau (w c t : ℝ) : ℝ := c * exp (uu c t) * Lam w c t

lemma exp_neg_mul_le {l s : ℝ} (hl : 1 ≤ l) (hs : 0 ≤ s) : exp (-s) * (l + s) ≤ l := by
  have h := add_one_le_exp s
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  nlinarith

lemma exp_neg_sq_mul_le {l s : ℝ} (hl : 3 / 2 ≤ l) (hs : 0 ≤ s) :
    exp (-s) ^ 2 * (l + s) ^ 3 ≤ l ^ 3 := by
  have h := add_one_le_exp (2 * s / 3)
  have hl0 : 0 < l := by linarith
  have h1 : l + s ≤ l * exp (2 * s / 3) := by nlinarith
  calc exp (-s) ^ 2 * (l + s) ^ 3 ≤ exp (-s) ^ 2 * (l * exp (2 * s / 3)) ^ 3 := by gcongr
    _ = l ^ 3 * (exp (-s) ^ 2 * exp (2 * s / 3) ^ 3) := by ring
    _ = l ^ 3 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]; push_cast
      rw [show 2 * -s + 3 * (2 * s / 3) = 0 by ring, exp_zero, mul_one]

lemma uu_eq (W : IsOmega w) (ht : 1 < t) : uu c t = kap w * c * exp (-(Dt w t)) := by
  have hl := log_pos ht
  have hk : kap w = exp (-(w + 1 / w)) := by
    have := L_kap W
    unfold L at this
    rw [← this, neg_neg, exp_log (kap_pos W)]
  rw [hk, uu, Dt, show c * exp (-t) * log t = c * exp (-t) * exp (log (log t)) by rw [exp_log hl]]
  rw [mul_assoc, ← exp_add, mul_comm (exp _) c, mul_assoc, ← exp_add]
  ring_nf

lemma L_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : L (x * y) = L x + L y := by
  unfold L; rw [log_mul hx.ne' hy.ne']; ring

lemma L_exp_neg (s : ℝ) : L (exp (-s)) = s := by unfold L; rw [log_exp, neg_neg]

lemma L_uu (W : IsOmega w) (hc : 0 < c) (ht : 1 < t) : L (uu c t) = Lam w c t := by
  rw [uu_eq W ht, L_mul (mul_pos (kap_pos W) hc) (exp_pos _), L_exp_neg]; rfl

/-- The common hypotheses: `0 < c ≤ c*`. -/
structure Sub (w t₀ cs c a b : ℝ) : Prop where
  W : IsOmega w
  T0 : IsT0 t₀
  hcs : cs ∈ Ioo 0 (c1 t₀)
  C : IsCrisis w cs
  hc : 0 < c
  hle : c ≤ cs
  H : IsCycle c a b

namespace Sub

lemma lt_c1 (S : Sub w t₀ cs c a b) : c < c1 t₀ := S.hle.trans_lt S.hcs.2

lemma beta_le (S : Sub w t₀ cs c a b) : beta w c ≤ b := by
  rcases S.hle.lt_or_eq with h | h
  · exact (beta_lt_b S.W S.T0 S.hcs.2 S.C S.hc h S.H).le
  · subst h; exact (S.C.cycle_eq S.W S.T0 S.hc S.H).le

lemma num (S : Sub w t₀ cs c a b) : CrisisNum cs := crisisNum S.W S.T0 S.hcs S.C

/-- Bounds for `Λ₀ = ln(1/κc)` and `v = κc`. -/
lemma lam0 (S : Sub w t₀ cs c a b) : 3.9037 ≤ L (kap w * c) ∧ kap w * c ≤ 0.020166 := by
  have hk := kap_pos S.W
  have h1 := (L_cs S.num).1
  have h2 : L cs ≤ L c := neg_le_neg (log_le_log S.hc S.hle)
  constructor
  · rw [L_mul hk S.hc, L_kap S.W]; linarith [m_lo S.W]
  · calc kap w * c ≤ 0.0972602 * 0.20733143 := by
          have := kap_hi S.W; have := S.num.hi; have := S.hle; have := S.hc
          gcongr; linarith
      _ ≤ _ := by norm_num

/-- The two quantities that are worst at `c*`. -/
lemma worst (S : Sub w t₀ cs c a b) {D : ℝ} (hD : 0 ≤ D) :
    kap w * c * L (kap w * c) ≤ 0.07875 ∧
      c ^ 2 * (L (kap w * c) + D) ^ 3 ≤ 0.0429864 * (3.9039 + D) ^ 3 := by
  have hk := kap_pos S.W
  have hcs := S.hcs.1
  obtain ⟨s, hs⟩ : ∃ s, s = L c - L cs := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    have : L cs ≤ L c := neg_le_neg (log_le_log S.hc S.hle)
    linarith
  have hce : c = cs * exp (-s) := by
    rw [hs, show -(L c - L cs) = log c - log cs by unfold L; ring, exp_sub, exp_log S.hc,
      exp_log hcs]
    field_simp
  have hL : L (kap w * c) = L (kap w * cs) + s := by
    rw [L_mul hk S.hc, L_mul hk hcs, hs]; ring
  have h1 : 3.9037 ≤ L (kap w * cs) := by
    rw [L_mul hk hcs, L_kap S.W]; linarith [m_lo S.W, (L_cs S.num).1]
  have h2 : L (kap w * cs) ≤ 3.9039 := by
    rw [L_mul hk hcs, L_kap S.W]; linarith [m_hi S.W, (L_cs S.num).2]
  have hv : kap w * cs ≤ 0.020166 := by
    calc kap w * cs ≤ 0.0972602 * 0.20733143 := by
          have := kap_hi S.W; have := S.num.hi
          gcongr
      _ ≤ _ := by norm_num
  constructor
  · rw [hL, hce]
    calc kap w * (cs * exp (-s)) * (L (kap w * cs) + s)
        = kap w * cs * (exp (-s) * (L (kap w * cs) + s)) := by ring
      _ ≤ kap w * cs * L (kap w * cs) := by
          have := exp_neg_mul_le (show 1 ≤ L (kap w * cs) by linarith) hs0
          gcongr
      _ ≤ 0.020166 * 3.9039 := by gcongr
      _ ≤ _ := by norm_num
  · rw [hL, hce]
    calc (cs * exp (-s)) ^ 2 * (L (kap w * cs) + s + D) ^ 3
        = cs ^ 2 * (exp (-s) ^ 2 * (L (kap w * cs) + D + s) ^ 3) := by ring
      _ ≤ cs ^ 2 * (L (kap w * cs) + D) ^ 3 := by
          have := exp_neg_sq_mul_le (show 3 / 2 ≤ L (kap w * cs) + D by linarith) hs0
          gcongr
      _ ≤ 0.20733143 ^ 2 * (3.9039 + D) ^ 3 := by
          have := S.num.hi
          gcongr
      _ ≤ _ := by gcongr; norm_num

end Sub

/-- Everything but the last estimate: `|S'|² ≥ ρ` follows from a bound in `t` alone. -/
lemma speed_right_of (S : Sub w t₀ cs c a b) (ht : 1 < t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ρ * (0.0528 * (3.9039 + Dt w t) ^ 3 * Dt w t) ≤ rr t ^ 2 * (t * (t - 1))) :
    ρ * (tau w c t * (tau w c t - b)) ≤
      (1 / Lam w c t - uu c t) ^ 2 * rr t ^ 2 * (t * (t - b)) := by
  have hD := Dt_nonneg S.W ht
  have hk := kap_pos S.W
  have hc := S.hc
  obtain ⟨h1, h2⟩ := S.lam0
  obtain ⟨h3, h4⟩ := S.worst hD
  have hb1 := S.H.b_lt_one
  have hβ := S.beta_le
  have hu := uu_eq (c := c) S.W ht
  set v := kap w * c with hv
  set l := L v with hl
  set D := Dt w t with hDdef
  have hv0 : 0 < v := mul_pos hk hc
  have hu0 : 0 < uu c t := by rw [hu]; positivity
  have huv : uu c t ≤ v := by
    rw [hu]; exact mul_le_of_le_one_right hv0.le (exp_le_one_iff.mpr (by linarith))
  have hLam : Lam w c t = l + D := rfl
  have hLp : 0 < l + D := by linarith
  have hτ : tau w c t ≤ c * exp v * (l + D) := by
    unfold tau; rw [hLam]; gcongr
  have hτ0 : 0 < tau w c t := by unfold tau; rw [hLam]; positivity
  have hτb : tau w c t - b ≤ c * exp v * D := by
    have : beta w c = c * exp v * l := rfl
    linarith [show c * exp v * (l + D) = c * exp v * l + c * exp v * D by ring]
  have hq : (1 - v * l) / (l + D) ≤ 1 / Lam w c t - uu c t := by
    rw [hLam, sub_div]
    have : uu c t ≤ v * l / (l + D) := by
      rw [le_div_iff₀ hLp, hu]
      have := exp_neg_mul_le (show 1 ≤ l by linarith) hD
      calc v * exp (-D) * (l + D) = v * (exp (-D) * (l + D)) := by ring
        _ ≤ v * l := by gcongr
    linarith
  have hq0 : 0 ≤ (1 - v * l) / (l + D) := div_nonneg (by linarith) hLp.le
  have hev : exp v ^ 2 ≤ 1.04126 := by
    rw [← exp_natCast_mul]
    have h6 : ((2 : ℕ) : ℝ) * v ≤ (40332 / 1000000 : ℚ) := by push_cast; linarith
    refine (exp_le_exp.mpr h6).trans ?_
    have := exp_le_of_check (40332 / 1000000) 1 8 (104126 / 100000) (by decide +kernel)
    push_cast at this ⊢; norm_num at this ⊢; linarith
  have hr : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
  calc ρ * (tau w c t * (tau w c t - b))
      ≤ ρ * (c * exp v * (l + D) * (c * exp v * D)) := by
        rcases le_or_gt (tau w c t) b with h5 | h5
        · have : tau w c t * (tau w c t - b) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hτ0.le (by linarith)
          have : 0 ≤ c * exp v * (l + D) * (c * exp v * D) := by positivity
          nlinarith
        · have : 0 ≤ tau w c t - b := by linarith
          gcongr
    _ = exp v ^ 2 * (c ^ 2 * (l + D) ^ 3) * (ρ * D) / (l + D) ^ 2 := by
        field_simp
    _ ≤ 1.04126 * (0.0429864 * (3.9039 + D) ^ 3) * (ρ * D) / (l + D) ^ 2 := by gcongr
    _ ≤ 0.9212 ^ 2 * (ρ * (0.0528 * (3.9039 + D) ^ 3 * D)) / (l + D) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have : 0 ≤ (3.9039 + D) ^ 3 * (ρ * D) := by positivity
        nlinarith
    _ ≤ (1 - v * l) ^ 2 * (rr t ^ 2 * (t * (t - 1))) / (l + D) ^ 2 := by
        gcongr
        linarith
    _ = ((1 - v * l) / (l + D)) ^ 2 * rr t ^ 2 * (t * (t - 1)) := by rw [div_pow]; field_simp
    _ ≤ (1 / Lam w c t - uu c t) ^ 2 * rr t ^ 2 * (t * (t - b)) := by gcongr

/-- **Proposition 9, `t > 1`.** -/
theorem speed_right (S : Sub w t₀ cs c a b) (ht : 1 < t) :
    1.19 * (tau w c t * (tau w c t - b)) ≤
      (1 / Lam w c t - uu c t) ^ 2 * rr t ^ 2 * (t * (t - b)) := by
  refine speed_right_of S ht (by norm_num) (le_trans ?_ (ineq1 S.W ht))
  have hD := Dt_nonneg S.W ht
  have : (3.9039 + Dt w t) ^ 3 ≤ (3.9045 + Dt w t) ^ 3 := by gcongr; norm_num
  have : 0 ≤ (3.9045 + Dt w t) ^ 3 * Dt w t := by positivity
  calc 1.19 * (0.0528 * (3.9039 + Dt w t) ^ 3 * Dt w t)
      ≤ 1.19 * (0.0528 * (3.9045 + Dt w t) ^ 3 * Dt w t) := by gcongr
    _ ≤ _ := by linarith

/-- Near the critical point the expansion is stronger. -/
theorem speed_right_near (S : Sub w t₀ cs c a b) (h1 : 1.76 ≤ t) (h2 : t ≤ 1.766) :
    4.1 * (tau w c t * (tau w c t - b)) ≤
      (1 / Lam w c t - uu c t) ^ 2 * rr t ^ 2 * (t * (t - b)) := by
  have ht : 1 < t := by linarith
  have hD := Dt_nonneg S.W ht
  have hw := winv_lo S.W
  have hlog : ∀ s, 1 < s → s ≤ t → log s ≤ 0.5688 := by
    intro s hs1 hs
    have : s ≤ 1.766 := hs.trans h2
    rw [log_le_iff_le_exp (by linarith)]
    have := exp_ge_of_check (5688 / 10000) 1 8 (17661 / 10000) (by decide +kernel)
    push_cast at this; norm_num at this ⊢; linarith
  have key : 9.7 * Dt w t ≤ rr t ^ 2 := by
    rcases le_or_gt t (1 / w) with h3 | h3
    · exact sq_ge_left S.W ht h3 fun s hs =>
        le_trans (by norm_num) (kappa_left S.W (ht.trans_le hs.1) hs.2)
    · refine sq_ge_right S.W h3.le fun s hs => ?_
      have hs1 : 1 < s := by linarith [hs.1]
      have hls := log_pos hs1
      have h4 := hlog s hs1 hs.2
      have h5 : 2 / 0.5688 ^ 2 ≤ 2 / log s ^ 2 := by gcongr
      norm_num at h5 ⊢; linarith [hs.1]
  have hr : rr t ^ 2 ≤ 0.01 ^ 2 := by
    have hl := log_pos ht
    have h4 := hlog t ht le_rfl
    have h5 : 0.5652 ≤ log t := by
      rw [le_log_iff_exp_le (by linarith)]
      have := exp_le_of_check (5652 / 10000) 1 8 (17599 / 10000) (by decide +kernel)
      push_cast at this; norm_num at this ⊢; linarith
    have h6 : 1 / 0.5688 ≤ 1 / log t := by gcongr
    have h7 : 1 / log t ≤ 1 / 0.5652 := by gcongr
    refine sq_le_sq' ?_ ?_ <;> unfold rr
    · norm_num at h7 ⊢; linarith
    · norm_num at h6 ⊢; linarith
  have hD1 : Dt w t ≤ 0.0001 := by linarith
  refine speed_right_of S ht (by norm_num) ?_
  have : 1.76 * 0.76 ≤ t * (t - 1) := by gcongr; linarith
  calc 4.1 * (0.0528 * (3.9039 + Dt w t) ^ 3 * Dt w t)
      ≤ 4.1 * (0.0528 * (3.9039 + 0.0001) ^ 3 * Dt w t) := by gcongr
    _ ≤ 9.7 * Dt w t * (1.76 * 0.76) := by nlinarith
    _ ≤ rr t ^ 2 * (t * (t - 1)) := by gcongr

end Crisis
