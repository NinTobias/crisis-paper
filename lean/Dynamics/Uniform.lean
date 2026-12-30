module

public import Dynamics.System

/-!
# Uniform constants for `c ∈ [cm, c*]`
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- Where `τ` is bounded, `t` stays away from `1` and `∞`. -/
lemma t_bounds (i : Idx w t₀ cs cm) (hcm : 0 < cm) (ht : 1 < t) {Y : ℝ} (h : tau w i.c t ≤ Y) :
    t ≤ 2 * (Y / cm) ∧ 1 / log t ≤ exp (Y / cm) := by
  have hL := i.Lam_ge ht
  have hc := i.sub.hc
  have h1 : Lam w i.c t ≤ Y / cm := by
    rw [le_div_iff₀ hcm]
    refine le_trans ?_ h
    unfold tau
    calc Lam w i.c t * cm ≤ Lam w i.c t * (i.c * exp (uu i.c t)) := by
          have : cm ≤ i.c * exp (uu i.c t) := i.le.trans
            (le_mul_of_one_le_right hc.le (one_le_exp (i.uu_pos ht).le))
          gcongr
      _ = _ := by ring
  have h2 : Mt t ≤ Y / cm := by
    rw [Lam_eq i.sub.W hc] at h1; linarith [(i.Lc hcm).1]
  have hl := log_pos ht
  constructor
  · have h3 := log_le_sub_one_of_pos hl
    have h4 := log_le_sub_one_of_pos (show 0 < t / 2 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h4
    have := log_two_lt_d9
    unfold Mt at h2; linarith
  · rw [one_div, ← exp_log (inv_pos.mpr hl), exp_le_exp, log_inv]
    unfold Mt at h2; linarith

lemma eta_gap (i : Idx w t₀ cs cm) {u v : ℝ} (hu : i.b ≤ u) (huv : u ≤ v) :
    i.b * (1 / u - 1 / v) / 2 ≤ eta i.b v - eta i.b u := by
  have hb := i.b_pos
  have h1 := eta_sq hb hu; have h2 := eta_sq hb (hu.trans huv)
  have a1 := eta_mem hb hu; have a2 := eta_mem hb (hu.trans huv)
  have h3 : eta i.b u ≤ eta i.b v := by
    rcases huv.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (eta_lt hb hu h).le
  have h4 : i.b * (1 / u - 1 / v) = (eta i.b v - eta i.b u) * (eta i.b v + eta i.b u) := by
    have : i.b * (1 / u - 1 / v) = i.b / u - i.b / v := by ring
    rw [this]; nlinarith
  rw [h4]; nlinarith [a1.1, a1.2, a2.1, a2.2]

lemma eta_gap_one (i : Idx w t₀ cs cm) {u : ℝ} (hu : i.b ≤ u) : i.b / u / 2 ≤ 1 - eta i.b u := by
  have hb := i.b_pos
  have h1 := eta_sq hb hu
  have a1 := eta_mem hb hu
  nlinarith [a1.1, a1.2]

/-- The rate function. -/
def ZZ (cm δ : ℝ) : ℝ := 1 + 2 * (1 / δ / cm) + exp (3 * (1 / δ / cm))
def rate (cm bm δ : ℝ) : ℝ := min (1 / 2) (min √(1 - bm) (0.4 * δ / ZZ cm δ ^ 2))

lemma ZZ_ge (hcm : 0 < cm) {δ : ℝ} (hδ : 0 < δ) : 1 ≤ ZZ cm δ := by
  unfold ZZ
  have : 0 < 1 / δ / cm := by positivity
  linarith [exp_pos (3 * (1 / δ / cm))]

lemma rate_rate (hcm : 0 < cm) {bm : ℝ} (hbm : bm < 1) : Rate (rate cm bm) := by
  intro δ hδ
  have h1 := ZZ_ge hcm hδ.1
  have h2 := hδ.1
  have h3 : 0 < √(1 - bm) := sqrt_pos.mpr (by linarith)
  exact ⟨lt_min (by norm_num) (lt_min h3 (by positivity)), min_le_left _ _⟩

lemma gap_aux {Z t δ b : ℝ} (hZ : 1 ≤ Z) (ht : 0 < t) (htZ : t ≤ Z) (hδ : δ ≤ 1 / 2)
    (hb : 0.8 ≤ b) : 0.4 * δ / Z ^ 2 ≤ b / t / 2 := by
  have h1 : t ≤ Z ^ 2 := by nlinarith
  have h2 : 0 < Z ^ 2 := by positivity
  calc 0.4 * δ / Z ^ 2 ≤ 0.4 * (1 / 2) / Z ^ 2 := by gcongr
    _ ≤ 0.8 / Z ^ 2 / 2 := by rw [div_div, div_le_div_iff₀ h2 (by positivity)]; linarith
    _ ≤ b / t / 2 := by gcongr

theorem IsSys.pos {i : Idx w t₀ cs cm} {S : Sys} {t₁ t₂ : ℝ} (R : IsSys i S t₁ t₂) (hcm : 0 < cm)
    {bm : ℝ} (hb : i.b ≤ bm) : Pos S (rate cm bm) := by
  intro δ hδ k y hy
  have hb0 := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have hb8 := i.sub.b_ge
  have hδ0 := hδ.1
  have hyO : y ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans_le hy.1, by linarith [hy.2]⟩
  obtain ⟨u, v, I⟩ := R.inv k
  have D := R.data k
  have hx := I.mapsO hyO
  set x := S.σ k y with hxdef
  have hx01 := D.sub hx
  have hr := I.right y hyO
  simp only [← hxdef] at hr
  set t := xi i.b x with ht
  have htb : i.b < t := lt_xi hb0 hx01
  have ht0 : 0 < t := hb0.trans htb
  have hxe : eta i.b t = x := eta_xi hb0 ⟨hx01.1.le, hx01.2⟩
  have hTb : i.b < Tm i.c t := D.lt x hx
  -- the value of `τ`
  have hT : Tm i.c t ≤ 1 / δ := by
    have h1 := xi_eta hb0 hTb.le
    rw [hr] at h1
    rw [← h1]
    unfold xi
    have h2 : δ ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact div_le_div₀ zero_le_one hb1.le hδ0 h2
  have hgmul := D.g1 x hx
  have hgp := D.g3 x hx
  have hgle := D.g2 x hx
  rw [R.g_eq k hx]
  simp only [← ht] at hgmul hgp hgle ⊢
  rw [hr, hxe] at hgmul
  have hZ1 := ZZ_ge hcm hδ0
  have hX : 0 < 1 / δ / cm := by positivity
  set Z := ZZ cm δ with hZ
  have hZ0 : 0 < Z := by linarith
  have r1 : rate cm bm δ ≤ 1 / 2 := min_le_left _ _
  have r2 : rate cm bm δ ≤ √(1 - bm) := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : rate cm bm δ ≤ 0.4 * δ / Z ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have r4 : 0.4 * δ / Z ^ 2 ≤ 0.8 * δ / Z := by
    rw [div_le_div_iff₀ (by positivity) hZ0]
    have : Z ≤ Z ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hδ0.le]
  have r5 : 0.4 * δ / Z ^ 2 ≤ 0.8 * δ / Z ^ 2 := by gcongr; norm_num
  have hτy : 0.8 * δ ≤ Tm i.c t * y :=
    mul_le_mul (by linarith) hy.1 hδ0.le (by linarith)
  have hT0 : 0 < Tm i.c t := by linarith
  have ht1 : t ≠ 1 := by
    intro h
    rw [Tm, h] at hTb
    have : f i.c (-1) = 0 := by unfold f; simp
    rw [this] at hTb; unfold f at hTb; simp at hTb; linarith
  rcases lt_or_gt_of_ne ht1 with h1 | h1
  · -- the branch `t < 1`
    have hO : t ∈ O0 i := ⟨htb, h1⟩
    have Q := i.pt hO
    have hP := one_lt_PP' i hO
    rw [Tm', ite_eq_left h1, ← Tm_lt i t, abs_of_pos (by positivity)] at hgmul
    have h3 : gt w i.c i.b t * PP i.c t * t * x = Tm i.c t * y := by
      have : gt w i.c i.b t * (Tm i.c t * PP i.c t / t) * (t ^ 2 * x) =
          Tm i.c t * (gt w i.c i.b t * PP i.c t * t * x) := by field_simp
      rw [this] at hgmul
      exact mul_left_cancel₀ hT0.ne' (by linear_combination hgmul)
    have h4 : 1 / L t ≤ exp (3 * (1 / δ / cm)) := by
      have h5 : L (phi i.c t) ≤ 3 * (1 / δ / cm) := by
        have e2 : Tm i.c t = i.c * exp (-phi i.c t) * L (phi i.c t) := by
          rw [Tm_lt]; unfold phi r; ring
        have e3 : 1 / 3 ≤ exp (-phi i.c t) := by
          rw [exp_neg, ← one_div]
          refine one_div_le_one_div_of_le (exp_pos _) ?_
          exact (exp_le_exp.mpr (by linarith [Q.U1])).trans (exp_one_lt_d9.le.trans (by norm_num))
        have e4 : cm * (1 / 3) * L (phi i.c t) ≤ 1 / δ := by
          refine le_trans ?_ hT
          rw [e2]; have := Q.LU; have := i.le; have := i.sub.hc; gcongr
        have : L (phi i.c t) ≤ 3 * (1 / δ) / cm := by rw [le_div_iff₀ hcm]; linarith
        linarith [show 3 * (1 / δ) / cm = 3 * (1 / δ / cm) by ring]
      rw [Q.Lam] at h5
      rw [one_div, ← exp_log (inv_pos.mpr Q.Lt), exp_le_exp, log_inv]
      have : L (L t) = -log (L t) := rfl
      linarith [(i.Lc hcm).1]
    have h5 : PP i.c t ≤ Z := by
      have a1 : A (phi i.c t) ≤ 1 := by
        have : 1 / L (phi i.c t) ≤ 1 / 3.5 := by have := Q.LU; gcongr
        unfold A; linarith [Q.U1]
      have a2 : A t ≤ Z := by unfold A; rw [hZ]; unfold ZZ; linarith
      unfold PP
      calc _ ≤ 1 * Z := mul_le_mul a1 a2 (A_pos ht0 h1).le zero_le_one
        _ = Z := one_mul Z
    have h6 : gt w i.c i.b t * PP i.c t * t * x ≤ gt w i.c i.b t * Z * 1 * 1 := by
      have := hx01.1; have := hx01.2; gcongr
    have h7 : gt w i.c i.b t * PP i.c t * t * x ≤ 1 * Z * 1 * x := by
      have := hx01.1; gcongr; linarith
    refine ⟨(r3.trans r4).trans ?_, (r3.trans r4).trans ?_, ?_⟩
    · rw [div_le_iff₀ hZ0]; linarith
    · rw [div_le_iff₀ hZ0]; linarith
    · have : x ≤ 1 / 2 := by
        rw [← hxe]; unfold eta
        rw [sqrt_le_left (by norm_num)]
        have : i.b ≤ i.b / t := by rw [le_div_iff₀ ht0]; nlinarith
        linarith
      linarith
  · -- the branches `t > 1`
    have hτ := Tm_gt i h1
    have hq := q_pos i h1
    obtain ⟨b1, b2⟩ := t_bounds i hcm h1 (hτ ▸ hT)
    have b3 : exp (1 / δ / cm) ≤ exp (3 * (1 / δ / cm)) := exp_le_exp.mpr (by linarith)
    have hl : 0 < 1 / log t := one_div_pos.mpr (log_pos h1)
    have hrZ : |rr t| ≤ Z := by
      rw [hZ]; unfold ZZ rr
      rw [abs_le]; constructor <;> linarith
    have htZ : t ≤ Z := by
      rw [hZ]; unfold ZZ; linarith [exp_pos (3 * (1 / δ / cm))]
    have hq1 : 1 / Lam w i.c t - uu i.c t ≤ 1 := by
      have : 1 / Lam w i.c t ≤ 1 / 3.9 := by have := i.Lam_ge h1; gcongr
      linarith [i.uu_pos h1]
    rw [Tm', ite_eq_right (not_lt.mpr h1.le), ← hτ, abs_mul, abs_mul, abs_div, abs_of_pos hT0,
      abs_of_pos ht0, abs_of_pos hq] at hgmul
    have h3 : gt w i.c i.b t * |rr t| * (1 / Lam w i.c t - uu i.c t) * t * x = Tm i.c t * y := by
      have : gt w i.c i.b t * (Tm i.c t * (|rr t| / t) * (1 / Lam w i.c t - uu i.c t)) * (t ^ 2 * x) =
          Tm i.c t * (gt w i.c i.b t * |rr t| * (1 / Lam w i.c t - uu i.c t) * t * x) := by
        field_simp
      rw [this] at hgmul
      exact mul_left_cancel₀ hT0.ne' (by linear_combination hgmul)
    have h6 : gt w i.c i.b t * |rr t| * (1 / Lam w i.c t - uu i.c t) * t * x ≤
        gt w i.c i.b t * Z * 1 * Z * 1 := by
      have := hx01.1; have := hx01.2; gcongr
    refine ⟨(r3.trans r5).trans ?_, r2.trans ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have : gt w i.c i.b t * Z * 1 * Z * 1 = gt w i.c i.b t * Z ^ 2 := by ring
      linarith
    · rw [← hxe]; unfold eta
      apply sqrt_le_sqrt
      have : i.b / t ≤ i.b := div_le_self hb0.le h1.le
      linarith
    · have h7 := eta_gap_one i htb.le
      rw [hxe] at h7
      linarith [gap_aux hZ1 ht0 htZ hδ.2 (by linarith : 0.8 ≤ i.b)]

/-- **Uniform constants**: one `ρ` and one rate function serve for all `c ∈ [cm, c*]`. -/
theorem uniform (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (hcm : cm ∈ Ioc 0 cs) :
    ∃ (ρ : ℝ) (η : ℝ → ℝ), 0 < ρ ∧ Rate η ∧ ∀ (i : Idx w t₀ cs cm) (S : Sys) (t₁ t₂ : ℝ),
      IsSys i S t₁ t₂ → Good S 0.917 0.995 ρ ∧ Pos S η := by
  obtain ⟨bm', hbm', hb'⟩ := exists_bm (w := w) (cm := cm) T0 hcs hcm
  obtain ⟨bm, hbm, hb8, hb⟩ : ∃ bm < 1, 0.8 < bm ∧ ∀ i : Idx w t₀ cs cm, i.b ≤ bm :=
    ⟨max bm' 0.81, max_lt hbm' (by norm_num), lt_max_of_lt_right (by norm_num),
      fun i => (hb' i).trans (le_max_left _ _)⟩
  obtain ⟨ρ₀, h0, f0⟩ := fine_zero (w := w) (t₀ := t₀) (cs := cs) hcm.1 hbm hb8 hb
  obtain ⟨ρ₁, h1, f1⟩ := fine_left W hcm.1 hbm hb
  obtain ⟨ρ₂, h2, f2⟩ := fine_right W hcm.1 hbm hb
  have hcm0 := hcm.1
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / cm := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hs : 0 < √(1 - bm) := sqrt_pos.mpr (by linarith)
  obtain ⟨ρ, hρ0, a0, a1, a2, a3, a4, a5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧
      ρ ≤ √(1 - bm) ∧ ρ ≤ 0.4 / (1 + exp X) ∧ ρ ≤ 0.4 / (2 * X) :=
    ⟨min ρ₀ (min ρ₁ (min ρ₂ (min √(1 - bm) (min (0.4 / (1 + exp X)) (0.4 / (2 * X)))))),
      by positivity, by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨ρ, rate cm bm, hρ0, rate_rate hcm.1 hbm, fun i S t₁ t₂ R => ⟨R.good hρ0
    ((f0 i).mono le_rfl a0) ((f1 i).mono le_rfl a1) ((f2 i).mono le_rfl a2) ?_ ?_ ?_, R.pos hcm.1 (hb i)⟩⟩
  · have : √(1 - bm) ≤ eta i.b 1 := by
      unfold eta; apply sqrt_le_sqrt; rw [div_one]; linarith [hb i]
    linarith
  · have hb1 := i.sub.H.b_lt_one
    have g1 := (t_bounds i hcm.1 R.h1 (R.e1.le.trans hb1.le)).2
    rw [← hX] at g1
    refine le_trans ?_ (eta_gap i hb1.le R.h1.le)
    have hl := log_pos R.h1
    have ht0 : 0 < t₁ := by linarith [R.h1]
    have g2 : log t₁ ≤ t₁ - 1 := log_le_sub_one_of_pos ht0
    -- `1 - 1/t₁ ≥ 1/(1 + e^X)`
    have g3 : 1 / (1 + exp X) ≤ 1 / 1 - 1 / t₁ := by
      have g4 : 1 / (t₁ - 1) ≤ exp X := (one_div_le_one_div_of_le hl g2).trans g1
      have g5 : 0 < t₁ - 1 := by linarith
      rw [div_le_iff₀ g5] at g4
      rw [div_one, one_sub_div ht0.ne', div_le_div_iff₀ (by positivity) ht0]
      nlinarith
    have g6 : 0.8 * (1 / (1 + exp X)) ≤ i.b * (1 / 1 - 1 / t₁) := by
      have := i.sub.b_ge
      have : 0 < 1 / (1 + exp X) := by positivity
      gcongr; linarith
    have : 0.4 / (1 + exp X) = 0.4 * (1 / (1 + exp X)) := by ring
    rw [this] at a4
    have : 0 < 1 / (1 + exp X) := by positivity
    linarith
  · have h0 := one_lt_winv W
    have hb1 := i.sub.H.b_lt_one
    have ht1 : 1 < t₂ := h0.trans_le R.h2
    have g1 := (t_bounds i hcm.1 ht1 (R.e2.le.trans hb1.le)).1
    rw [← hX] at g1
    refine le_trans ?_ (eta_gap_one i (by linarith))
    have g2 : 0.8 / (2 * X) ≤ i.b / t₂ := by
      have := i.sub.b_ge; have : 0 < t₂ := by linarith
      gcongr; linarith
    have : 0.8 / (2 * X) = 2 * (0.4 / (2 * X)) := by ring
    have : 0 < 0.4 / (2 * X) := by positivity
    linarith

end Crisis
