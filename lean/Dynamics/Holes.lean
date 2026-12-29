import Dynamics.Transfer

/-!
# Covering, minorisation, and the decay of mass through the hole
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace Transfer

variable {S : Sys} {r θ ρ : ℝ}

/-- The inverse branch of `Sⁿ` that belongs to a word. -/
def sig (S : Sys) : List (Fin 3) → ℝ → ℝ
  | [], y => y
  | i :: l, y => sig S l (S.σ i y)

/-- The weight of `sig`. -/
def Wt (S : Sys) : List (Fin 3) → ℝ → ℝ
  | [], _ => 1
  | i :: l, y => S.g i (S.σ i y) * Wt S l (S.σ i y)

/-- Uniform positivity of the weights away from the ends of `(0,1)`. -/
def Pos (S : Sys) (η : ℝ → ℝ) : Prop :=
  ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ i, ∀ y ∈ Icc δ (1 - δ),
    η δ ≤ S.g i (S.σ i y) ∧ S.σ i y ∈ Icc (η δ) (1 - η δ)

/-- `η` maps `(0, 1/2]` to itself. -/
def Rate (η : ℝ → ℝ) : Prop := ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), η δ ∈ Ioc (0 : ℝ) (1 / 2)

/-- Lower bounds for `Wt`. -/
def low (η : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, δ => η δ * low η n (η δ)

lemma low_pos {η : ℝ → ℝ} (hη : Rate η) : ∀ n, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), 0 < low η n δ
  | 0, _, _ => one_pos
  | n + 1, δ, hδ => mul_pos (hη δ hδ).1 (low_pos hη n _ (hη δ hδ))

lemma low_le {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) : ∀ (l : List (Fin 3)), ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
    ∀ y ∈ Icc δ (1 - δ), low η l.length δ ≤ Wt S l y
  | [], _, _, _, _ => le_rfl
  | i :: l, δ, hδ, y, hy => by
    obtain ⟨h1, h2⟩ := hP δ hδ i y hy
    have h3 := low_le hη hP l _ (hη δ hδ) _ h2
    exact mul_le_mul h1 h3 (low_pos hη _ _ (hη δ hδ)).le ((hη δ hδ).1.le.trans h1)

namespace Good

variable (G : Good S r θ ρ)
include G

lemma sig_mem : ∀ (l : List (Fin 3)), ∀ y ∈ Icc (0 : ℝ) 1, sig S l y ∈ Icc (0 : ℝ) 1
  | [], _, hy => hy
  | i :: l, _, hy => sig_mem l _ (G.mC i hy)

lemma sig_memO : ∀ (l : List (Fin 3)), ∀ y ∈ Ioo (0 : ℝ) 1, sig S l y ∈ Ioo (0 : ℝ) 1
  | [], _, hy => hy
  | i :: l, _, hy => sig_memO l _ (G.mI i hy)

lemma sig_contr : ∀ (l : List (Fin 3)), ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |sig S l x - sig S l y| ≤ r ^ l.length * |x - y|
  | [], _, _, _, _ => by simp [sig]
  | i :: l, x, hx, y, hy => by
    have h1 := sig_contr l _ (G.mC i hx) _ (G.mC i hy)
    have h2 := G.contr i x hx y hy
    have := G.r0
    calc |sig S l (S.σ i x) - sig S l (S.σ i y)| ≤ r ^ l.length * (r * |x - y|) :=
          h1.trans (by gcongr)
      _ = _ := by rw [List.length_cons]; ring

lemma nice_iter {φ : ℝ → ℝ} (h : Nice φ) : ∀ n, Nice (S.P^[n] φ)
  | 0 => h
  | n + 1 => by rw [Function.iterate_succ_apply']; exact G.nice_P (nice_iter h n)

lemma nonneg_iter {φ : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) :
    ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ (S.P^[n] φ) x
  | 0 => h
  | n + 1 => by rw [Function.iterate_succ_apply']; exact G.P_nonneg (nonneg_iter h n)

/-- One word contributes to the iterated transfer operator. -/
lemma iter_ge {φ : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) : ∀ (l : List (Fin 3)),
    ∀ y ∈ Ioo (0 : ℝ) 1, Wt S l y * φ (sig S l y) ≤ (S.P^[l.length] φ) y
  | [], y, _ => by simp [Wt, sig]
  | i :: l, y, hy => by
    rw [List.length_cons, Function.iterate_succ_apply']
    have h1 := iter_ge h l _ (G.mI i hy)
    calc Wt S (i :: l) y * φ (sig S (i :: l) y)
        = S.g i (S.σ i y) * (Wt S l (S.σ i y) * φ (sig S l (S.σ i y))) := by
          simp only [Wt, sig]; ring
      _ ≤ S.g i (S.σ i y) * (S.P^[l.length] φ) (S.σ i y) :=
          mul_le_mul_of_nonneg_left h1 (G.g0 i _)
      _ ≤ _ := Finset.single_le_sum
          (f := fun i => S.g i (S.σ i y) * (S.P^[l.length] φ) (S.σ i y))
          (fun j _ => mul_nonneg (G.g0 j _) (G.nonneg_iter h _ _ (G.mI j hy))) (Finset.mem_univ i)

/-- A point survives `n` steps or falls into the hole before. -/
lemma cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∀ n : ℕ,
    (∃ l : List (Fin 3), l.length = n ∧ ∃ y ∈ Icc (0 : ℝ) 1, sig S l y = x) ∨
    ∃ l : List (Fin 3), l.length < n ∧ ∃ y ∈ Ioo (S.q 1) (S.p 2), sig S l y = x
  | 0 => Or.inl ⟨[], rfl, x, hx, rfl⟩
  | n + 1 => by
    rcases cover hx n with ⟨l, hl, y, hy, e⟩ | ⟨l, hl, y, hy, e⟩
    · have key : ∀ i, y ∈ Icc (S.p i) (S.q i) → ∃ l : List (Fin 3), l.length = n + 1 ∧
          ∃ y ∈ Icc (0 : ℝ) 1, sig S l y = x := by
        intro i hi
        obtain ⟨z, hz, ez⟩ := G.surj i hi
        exact ⟨i :: l, by simp [hl], z, hz, by simp only [sig, ez, e]⟩
      rcases le_or_gt y (S.q 0) with h | h
      · exact Or.inl (key 0 ⟨by rw [G.p0]; exact hy.1, h⟩)
      rcases le_or_gt y (S.q 1) with h' | h'
      · exact Or.inl (key 1 ⟨by rw [← G.q0]; exact h.le, h'⟩)
      rcases lt_or_ge y (S.p 2) with h'' | h''
      · exact Or.inr ⟨l, by omega, y, ⟨h', h''⟩, e⟩
      · exact Or.inl (key 2 ⟨h'', by rw [G.q2]; exact hy.2⟩)
    · exact Or.inr ⟨l, by omega, y, hy, e⟩

lemma sig_zeros (l : List (Fin 3)) : ∀ k, sig S (List.replicate k 0 ++ l) 0 = sig S l 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [sig, G.fix0]; exact sig_zeros l k

lemma mem_hole {y : ℝ} (hy : y ∈ Icc (S.q 1) (S.p 2)) : y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨o0, o1, o2⟩ := G.order
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Every point is close to a whole cylinder of level `n`. -/
lemma near_cyl {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) : ∃ l : List (Fin 3), l.length = n ∧
    ∀ y ∈ Icc (0 : ℝ) 1, |sig S l y - x| ≤ (S.p 2 - S.q 1) + r ^ n := by
  have hr := G.r0
  have h1 : ∀ l : List (Fin 3), l.length = n → ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      |sig S l y - sig S l z| ≤ r ^ n := by
    intro l hl y hy z hz
    refine (G.sig_contr l y hy z hz).trans ?_
    rw [hl]
    have : |y - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
    exact mul_le_of_le_one_right (by positivity) this
  have hh := G.q1
  rcases G.cover hx n with ⟨l, hl, z, hz, e⟩ | ⟨l, hl, z, hz, e⟩
  · refine ⟨l, hl, fun y hy => ?_⟩
    rw [← e]; linarith [h1 l hl y hy z hz]
  · have hl' : (List.replicate (n - 1 - l.length) 0 ++ (2 :: l) : List (Fin 3)).length = n := by
      simp; omega
    refine ⟨_, hl', fun y hy => ?_⟩
    have e1 : sig S (List.replicate (n - 1 - l.length) 0 ++ (2 :: l)) 0 = sig S l (S.p 2) := by
      rw [G.sig_zeros]; simp only [sig, G.top]
    have e2 := h1 _ hl' y hy 0 ⟨le_rfl, zero_le_one⟩
    rw [e1] at e2
    have m1 := G.mem_hole (y := z) ⟨hz.1.le, hz.2.le⟩
    have m2 := G.mem_hole (y := S.p 2) ⟨hh, le_rfl⟩
    have e3 := G.sig_contr l (S.p 2) (Ioo_subset_Icc_self m2) z (Ioo_subset_Icc_self m1)
    rw [e] at e3
    have e4 : r ^ l.length * |S.p 2 - z| ≤ S.p 2 - S.q 1 := by
      rw [abs_of_pos (by linarith [hz.2])]
      calc r ^ l.length * (S.p 2 - z) ≤ 1 * (S.p 2 - z) := by
            have := pow_le_one₀ hr G.r1.le (n := l.length)
            have := hz.2; gcongr
        _ ≤ _ := by linarith [hz.1]
    calc _ = |(sig S (List.replicate (n - 1 - l.length) 0 ++ (2 :: l)) y - sig S l (S.p 2)) +
          (sig S l (S.p 2) - x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

end Good

/-- Nonnegative functions whose variation is at most `B` times their mass. -/
structure Cone (B : ℝ) (φ : ℝ → ℝ) : Prop where
  nice : Nice φ
  nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x
  var : VB φ (Ioo 0 1) (B * mass φ)

lemma mass_nonneg {φ : ℝ → ℝ} (hN : Nice φ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) : 0 ≤ mass φ := by
  have := integral_mono_Ioo zero_le_one (Nice.const 0) hN h
  simpa [mass] using this

lemma Cone.mass0 {B : ℝ} {φ : ℝ → ℝ} (h : Cone B φ) : 0 ≤ mass φ := mass_nonneg h.nice h.nonneg

lemma le_sup {φ : ℝ → ℝ} {V : ℝ} (hN : Nice φ) (hV : VB φ (Ioo 0 1) V) :
    ∀ x ∈ Ioo (0 : ℝ) 1, φ x ≤ V + mass φ := by
  obtain ⟨K, h1, h2⟩ := hV
  intro x hx
  have := le_mean zero_lt_one subset_rfl hN h1 h2 hx
  simpa [mass] using this

/-- On one of `ℓ > 2B` equal intervals a function of the cone is at least half its mean. -/
lemma Cone.half {B : ℝ} {φ : ℝ → ℝ} (h : Cone B φ) {ℓ : ℕ} (hℓ : 2 * B < ℓ) (hℓ0 : 0 < ℓ) :
    ∃ j < ℓ, ∀ x ∈ Ioo ((j : ℝ) / ℓ) ((j + 1 : ℝ) / ℓ), mass φ / 2 ≤ φ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, h1, h2⟩ := h.var
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  set V := B * mass φ
  have sub : ∀ j < ℓ, Ioo ((j : ℝ) / ℓ) ((j + 1 : ℝ) / ℓ) ⊆ Ioo 0 1 := by
    intro j hj
    refine Ioo_subset_Ioo (by positivity) ?_
    rw [div_le_one hl]; exact_mod_cast hj
  let k : ℕ → ℝ := fun j => if j = 0 then 0 else if j = ℓ then V else K (j / ℓ)
  have hk1 : ∀ j < ℓ, ∀ x ∈ Ioo ((j : ℝ) / ℓ) ((j + 1 : ℝ) / ℓ), k j ≤ K x ∧ K x ≤ k (j + 1) := by
    intro j hj x hx
    have hx' := sub j hj hx
    constructor
    · by_cases h0 : j = 0
      · simp only [k, h0, if_true]; exact (h2 x hx').1
      · simp only [k, h0, hj.ne, if_false]
        refine h1.mono_le ⟨?_, hx.1.trans hx'.2⟩ hx' hx.1.le
        have : 0 < j := Nat.pos_of_ne_zero h0
        positivity
    · by_cases h0 : j + 1 = ℓ
      · simp only [k, h0, if_true, hℓ0.ne', if_false]; exact (h2 x hx').2
      · have hj' : j + 1 < ℓ := lt_of_le_of_ne hj h0
        simp only [k, h0, Nat.succ_ne_zero, if_false]
        push_cast
        refine h1.mono_le hx' ⟨hx'.1.trans hx.2, ?_⟩ hx.2.le
        rw [div_lt_one hl]; exact_mod_cast hj'
  have hint : ∀ j < ℓ, ∫ x in ((j : ℝ) / ℓ)..(((j + 1 : ℕ) : ℝ) / ℓ), φ x ≤
      (mass φ / 2 + (k (j + 1) - k j)) / ℓ := by
    intro j hj
    push_cast
    obtain ⟨z, hz, hz'⟩ := hcon j hj
    have hle : (j : ℝ) / ℓ ≤ (j + 1) / ℓ := by gcongr; linarith
    have := integral_mono_Ioo hle h.nice (Nice.const (mass φ / 2 + (k (j + 1) - k j)))
      fun x hx => by
        have a1 := hk1 j hj x hx
        have a2 := hk1 j hj z hz
        have a3 : |φ x - φ z| ≤ k (j + 1) - k j := by
          rcases le_total x z with g | g
          · have := h1 x (sub j hj hx) z (sub j hj hz) g
            rw [abs_sub_comm]; linarith
          · have := h1 z (sub j hj hz) x (sub j hj hx) g; linarith
        linarith [(abs_le.mp a3).2]
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / ℓ) (n := ℓ) (fun j _ => h.nice.ii _ _)
  simp only [Nat.cast_zero, zero_div, div_self hl.ne'] at hsum
  have hle := Finset.sum_le_sum fun j (hj : j ∈ Finset.range ℓ) => hint j (Finset.mem_range.mp hj)
  rw [hsum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_const,
    Finset.card_range] at hle
  have k0 : k 0 = 0 := by simp [k]
  have kl : k ℓ = V := by simp [k, hℓ0.ne']
  rw [k0, kl, le_div_iff₀ hl, nsmul_eq_mul] at hle
  change mass φ * ℓ ≤ _ at hle
  have hm := h.mass0
  rcases hm.eq_or_lt with h0 | h0
  · obtain ⟨z, hz, hz'⟩ := hcon 0 hℓ0
    have := h.nonneg z (sub 0 hℓ0 hz)
    rw [← h0] at hz'; linarith
  · have : V < mass φ * ℓ / 2 := by
      change B * mass φ < _
      nlinarith
    nlinarith

/-- **Minorisation.** The constants depend only on `r`, `η`, `B` and `δ₀`. -/
theorem minor (hr1 : r < 1) {η : ℝ → ℝ} (hη : Rate η) (B : ℝ) {δ₀ : ℝ}
    (hδ : δ₀ ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ (n : ℕ) (κ h₀ : ℝ), 0 < κ ∧ 0 < h₀ ∧ ∀ (S : Sys) (θ ρ : ℝ), Good S r θ ρ → Pos S η →
      S.p 2 - S.q 1 ≤ h₀ → ∀ φ, Cone B φ → ∀ y ∈ Icc δ₀ (1 - δ₀),
        κ * mass φ ≤ (S.P^[n] φ) y := by
  obtain ⟨ℓ, hℓ, hℓ0⟩ : ∃ ℓ : ℕ, 2 * B < ℓ ∧ 0 < ℓ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * B)
    exact ⟨m + 1, by push_cast; linarith, Nat.succ_pos m⟩
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (8 * ℓ) by positivity) hr1
  have hlow := low_pos hη n δ₀ hδ
  refine ⟨n, low η n δ₀ / 2, 1 / (8 * ℓ), by positivity, by positivity, ?_⟩
  intro S θ ρ G hP hh φ hφ y hy
  obtain ⟨j, hj, hj'⟩ := hφ.half hℓ hℓ0
  have hjl : (j + 1 : ℝ) ≤ ℓ := by exact_mod_cast hj
  have hx : ((j : ℝ) + 1 / 2) / ℓ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hl]; linarith⟩
  obtain ⟨l, hl1, hl2⟩ := G.near_cyl hx n
  have hyO : y ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1.trans_le hy.1, by linarith [hy.2, hδ.1]⟩
  have h1 := hl2 y (Ioo_subset_Icc_self hyO)
  have h2 : |sig S l y - (j + 1 / 2) / ℓ| < 1 / (2 * ℓ) := by
    have : 1 / (8 * (ℓ : ℝ)) + 1 / (8 * ℓ) < 1 / (2 * ℓ) := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have e1 : ((j : ℝ) + 1 / 2) / ℓ - 1 / (2 * ℓ) = j / ℓ := by field_simp; ring
  have e2 : ((j : ℝ) + 1 / 2) / ℓ + 1 / (2 * ℓ) = (j + 1) / ℓ := by field_simp; ring
  have h3 := hj' (sig S l y) ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
  have h4 := G.iter_ge hφ.nonneg l y hyO
  have h5 := low_le hη hP l δ₀ hδ y hy
  rw [hl1] at h4 h5
  have := hφ.mass0
  calc low η n δ₀ / 2 * mass φ = low η n δ₀ * (mass φ / 2) := by ring
    _ ≤ Wt S l y * φ (sig S l y) := mul_le_mul h5 h3 (by positivity) (hlow.le.trans h5)
    _ ≤ _ := h4

namespace Good

variable (G : Good S r θ ρ)
include G

lemma mass_P_le {φ : ℝ → ℝ} (hN : Nice φ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) :
    mass (S.P φ) ≤ mass φ := by
  have h1 := G.mass_P hN
  have h2 := integral_mono_Ioo G.q1 (Nice.const 0) hN fun x hx =>
    h x (G.mem_hole ⟨hx.1.le, hx.2.le⟩)
  simp only [intervalIntegral.integral_zero] at h2
  linarith

lemma mass_iter_le {φ : ℝ → ℝ} (hN : Nice φ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (m : ℕ) :
    ∀ n, mass (S.P^[m + n] φ) ≤ mass (S.P^[m] φ)
  | 0 => le_rfl
  | n + 1 => by
    rw [← add_assoc, Function.iterate_succ_apply']
    exact (G.mass_P_le (G.nice_iter hN _) (G.nonneg_iter h _)).trans (mass_iter_le hN h m n)

/-- Mass that is present on an interval inside the hole is lost. -/
lemma loss {φ : ℝ → ℝ} (hN : Nice φ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) {u v m : ℝ}
    (hu : S.q 1 ≤ u) (huv : u ≤ v) (hv : v ≤ S.p 2) (hm : ∀ x ∈ Ioo u v, m ≤ φ x) :
    mass (S.P φ) ≤ mass φ - (v - u) * m := by
  have h1 := G.mass_P hN
  have h2 := integral_mono_Ioo huv (Nice.const m) hN hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : ∀ a b, S.q 1 ≤ a → a ≤ b → b ≤ S.p 2 → 0 ≤ ∫ x in a..b, φ x := by
    intro a b ha hab hb
    have := integral_mono_Ioo hab (Nice.const 0) hN fun x hx =>
      h x (G.mem_hole ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)
    simpa using this
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hN.ii (S.q 1) u) (hN.ii u v)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hN.ii (S.q 1) v) (hN.ii v (S.p 2))
  linarith [h3 _ _ le_rfl hu (huv.trans hv), h3 _ _ (hu.trans huv) hv le_rfl]

/-- **Lemma 11**: every interval contains an interval that is mapped into the hole. -/
lemma escape {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) (hh : S.q 1 < S.p 2) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ∀ φ, Nice φ →
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) → ∀ m, 0 ≤ m → (∀ x ∈ Ioo a b, m ≤ φ x) →
        mass (S.P^[n] φ) ≤ mass φ - ε * m := by
  obtain ⟨o0, o1, o2⟩ := G.order
  have hr0 := G.r0
  -- a word and an interval inside the hole that it maps into `(a,b)`
  obtain ⟨l, u, v, hu, huv, hv, hl⟩ : ∃ (l : List (Fin 3)) (u v : ℝ), S.q 1 ≤ u ∧ u < v ∧
      v ≤ S.p 2 ∧ ∀ y ∈ Ioo u v, sig S l y ∈ Ioo a b := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (b - a) / 2 by linarith) G.r1
    have hx : (a + b) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases G.cover hx n with ⟨l, hl, z, hz, e⟩ | ⟨l, hl, z, hz, e⟩
    · refine ⟨l, S.q 1, S.p 2, le_rfl, hh, le_rfl, fun y hy => ?_⟩
      have hy' := Ioo_subset_Icc_self (G.mem_hole ⟨hy.1.le, hy.2.le⟩)
      have h1 := G.sig_contr l y hy' z hz
      rw [e, hl] at h1
      have h2 : |y - z| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hy'.1, hy'.2, hz.1, hz.2]
      have h3 : r ^ n * |y - z| ≤ r ^ n := mul_le_of_le_one_right (by positivity) h2
      have h4 := abs_lt.mp ((h1.trans h3).trans_lt hn)
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · refine ⟨l, z, min (S.p 2) (z + (b - a) / 2), hz.1.le, lt_min hz.2 (by linarith),
        min_le_left _ _, fun y hy => ?_⟩
      have hy2 := lt_min_iff.mp hy.2
      have hy' := Ioo_subset_Icc_self (G.mem_hole (y := y) ⟨hz.1.le.trans hy.1.le, hy2.1.le⟩)
      have hz' := Ioo_subset_Icc_self (G.mem_hole (y := z) ⟨hz.1.le, hz.2.le⟩)
      have h1 := G.sig_contr l y hy' z hz'
      rw [e] at h1
      have h3 : r ^ l.length * |y - z| ≤ |y - z| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0 G.r1.le)
      have h2 : |y - z| < (b - a) / 2 := by
        rw [abs_of_pos (by linarith [hy.1])]; linarith [hy2.2]
      have h4 := abs_lt.mp ((h1.trans h3).trans_lt h2)
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  set δ := min (1 / 2) (min (S.q 1) (1 - S.p 2)) with hδdef
  have hδ : δ ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (lt_min (by linarith) (by linarith)), min_le_left _ _⟩
  have d1 : δ ≤ S.q 1 := (min_le_right _ _).trans (min_le_left _ _)
  have d2 : δ ≤ 1 - S.p 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlow := low_pos hη l.length δ hδ
  refine ⟨l.length + 1, min 1 ((v - u) * low η l.length δ), lt_min one_pos
    (mul_pos (by linarith) hlow), min_le_left _ _, fun φ hN h m hm hφ => ?_⟩
  have h1 := G.mass_iter_le hN h 0 l.length
  rw [zero_add, Function.iterate_zero, id] at h1
  rw [Function.iterate_succ_apply']
  have h2 := G.loss (G.nice_iter hN l.length) (G.nonneg_iter h _) hu huv.le hv
    (m := low η l.length δ * m) fun y hy => by
      have hy1 : y ∈ Icc δ (1 - δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h3 := low_le hη hP l δ hδ y hy1
      refine le_trans ?_ (G.iter_ge h l y (G.mem_hole ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩))
      exact mul_le_mul h3 (hφ _ (hl y hy)) hm (hlow.le.trans h3)
  have h3 : min 1 ((v - u) * low η l.length δ) * m ≤ (v - u) * low η l.length δ * m := by
    gcongr; exact min_le_right _ _
  linarith

/-- A fixed proportion of the mass of a function of the cone escapes in a bounded time. -/
lemma escape_cone {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) (hh : S.q 1 < S.p 2) (B : ℝ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ∀ φ, Cone B φ → mass (S.P^[n] φ) ≤ (1 - ε) * mass φ := by
  obtain ⟨ℓ, hℓ, hℓ0⟩ : ∃ ℓ : ℕ, 2 * B < ℓ ∧ 0 < ℓ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * B)
    exact ⟨m + 1, by push_cast; linarith, Nat.succ_pos m⟩
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have key : ∀ k ≤ ℓ, ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ∀ j < k, ∀ φ, Nice φ →
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) → ∀ m, 0 ≤ m →
      (∀ x ∈ Ioo ((j : ℝ) / ℓ) ((j + 1 : ℝ) / ℓ), m ≤ φ x) →
        mass (S.P^[n] φ) ≤ mass φ - ε * m := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, 1, one_pos, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro hk
      obtain ⟨n, ε, h1, h1', h2⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨n', ε', k1, k1', k2⟩ := G.escape hη hP hh (a := (k : ℝ) / ℓ) (b := (k + 1 : ℝ) / ℓ)
        (by positivity) (by gcongr; linarith) (by rw [div_le_one hl]; exact_mod_cast hk)
      refine ⟨n + n', min ε ε', lt_min h1 k1, (min_le_left _ _).trans h1', fun j hj φ hN h m hm hφ => ?_⟩
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with g | g
      · have := h2 j g φ hN h m hm hφ
        have := G.mass_iter_le hN h n n'
        have : min ε ε' * m ≤ ε * m := by gcongr; exact min_le_left _ _
        linarith
      · subst g
        have := k2 φ hN h m hm hφ
        have := G.mass_iter_le hN h n' n
        rw [add_comm n' n] at this
        have : min ε ε' * m ≤ ε' * m := by gcongr; exact min_le_right _ _
        linarith
  obtain ⟨n, ε, h1, h1', h2⟩ := key ℓ le_rfl
  refine ⟨n, ε / 2, by positivity, by linarith, fun φ hφ => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hφ.half hℓ hℓ0
  have := h2 j hj φ hφ.nice hφ.nonneg _ (by have := hφ.mass0; positivity) hj'
  linarith

/-- The variation of the iterates of `1` stays bounded. -/
lemma var_iter {φ : ℝ → ℝ} {V : ℝ} (hN : Nice φ) (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x)
    (hV : VB φ (Ioo 0 1) V) (hV' : θ * V + 2 * θ / ρ * mass φ ≤ V) :
    ∀ n, VB (S.P^[n] φ) (Ioo 0 1) V
  | 0 => hV
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    refine (G.lasota_yorke (G.nice_iter hN n) (G.nonneg_iter h n) (var_iter hN h hV hV' n)).mono ?_
    have h1 := G.mass_iter_le hN h 0 n
    rw [zero_add, Function.iterate_zero, id] at h1
    have := G.θ0; have := G.ρ0
    have : 2 * θ / ρ * mass (S.P^[n] φ) ≤ 2 * θ / ρ * mass φ := by gcongr
    linarith

/-- **Theorem 13, abstract form**: almost every point falls into the hole. -/
theorem mass_tendsto_zero {η : ℝ → ℝ} (hη : Rate η) (hP : Pos S η) (hh : S.q 1 < S.p 2) :
    Tendsto (fun n => mass (S.P^[n] fun _ => 1)) atTop (𝓝 0) := by
  have hN : Nice fun _ => (1 : ℝ) := Nice.const 1
  have h0 : ∀ x ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) x := fun _ _ => zero_le_one
  have hθ0 := G.θ0; have hθ1 := G.θ1; have hρ := G.ρ0
  have m1 : mass (fun _ => 1) = 1 := by simp [mass]
  set V := 2 * θ / ρ / (1 - θ) with hVdef
  have hV0 : 0 ≤ V := div_nonneg (by positivity) (by linarith)
  have hVe : θ * V + 2 * θ / ρ * 1 = V := by
    rw [hVdef]; have : 1 - θ ≠ 0 := by linarith
    field_simp; ring
  have hvar := G.var_iter hN h0 ((VB.const 1 _).mono hV0) (by rw [m1, hVe])
  have hanti : Antitone fun n => mass (S.P^[n] fun _ => 1) :=
    antitone_nat_of_succ_le fun n => G.mass_iter_le hN h0 n 1
  have hnn : ∀ n, 0 ≤ mass (S.P^[n] fun _ => 1) := fun n =>
    mass_nonneg (G.nice_iter hN n) (G.nonneg_iter h0 n)
  have hbdd : BddBelow (range fun n => mass (S.P^[n] fun _ => 1)) := ⟨0, by
    rintro _ ⟨n, rfl⟩; exact hnn n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set m := ⨅ n, mass (S.P^[n] fun _ => 1) with hm
  have hm0 : 0 ≤ m := le_ciInf hnn
  rcases hm0.eq_or_lt with h | h
  · rwa [← h] at hlim
  · exfalso
    obtain ⟨n, ε, hε, hε1, key⟩ := G.escape_cone hη hP hh (V / m)
    have h1 : ∀ k, mass (S.P^[n + k] fun _ => 1) ≤ (1 - ε) * mass (S.P^[k] fun _ => 1) := by
      intro k
      rw [Function.iterate_add_apply]
      refine key _ ⟨G.nice_iter hN k, G.nonneg_iter h0 k, (hvar k).mono ?_⟩
      have : m ≤ mass (S.P^[k] fun _ => 1) := ciInf_le hbdd k
      rw [div_mul_eq_mul_div, le_div_iff₀ h]; gcongr
    have h2 := le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat n).mpr hlim)
      (hlim.const_mul (1 - ε)) fun k => by rw [add_comm k n]; exact h1 k
    nlinarith

end Good

/-- **Theorem 14, abstract form**: the total mass of the iterates has the exact order `1/|hole|`. -/
theorem lifetime (hr1 : r < 1) {η : ℝ → ℝ} (hη : Rate η)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : θ * B + 2 * θ / ρ < B) {δ₀ : ℝ} (hδ : δ₀ ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ h₀ C₁ C₂ : ℝ, 0 < h₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ S : Sys, Good S r θ ρ → Pos S η →
      0 < S.p 2 - S.q 1 → S.p 2 - S.q 1 ≤ h₀ → δ₀ ≤ S.q 1 → S.p 2 ≤ 1 - δ₀ → ∀ φ, Cone B φ →
        Summable (fun k => mass (S.P^[k] φ)) ∧
        C₁ * mass φ / (S.p 2 - S.q 1) ≤ ∑' k, mass (S.P^[k] φ) ∧
        ∑' k, mass (S.P^[k] φ) ≤ C₂ * mass φ / (S.p 2 - S.q 1) := by
  obtain ⟨n, κ, h₁, hκ, hh₁, hmin⟩ := minor hr1 hη B hδ
  have hg : 0 < B - θ * B - 2 * θ / ρ := by linarith
  refine ⟨min h₁ ((B - θ * B - 2 * θ / ρ) / (B * (B + 1) + 1)), 1 / (B + 1), 1 / κ,
    lt_min hh₁ (by positivity), by positivity, by positivity, ?_⟩
  intro S G hP hH hH' hl hu φ hφ
  set H := S.p 2 - S.q 1 with hHdef
  have hH1 := hH'.trans (min_le_left _ _)
  have hH2 := hH'.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hH2
  have hstep : ∀ ψ, Cone B ψ → mass ψ - (B + 1) * H * mass ψ ≤ mass (S.P ψ) ∧ Cone B (S.P ψ) := by
    intro ψ hψ
    have hm := hψ.mass0
    have h1 : mass ψ - (B + 1) * H * mass ψ ≤ mass (S.P ψ) := by
      rw [G.mass_P hψ.nice]
      have := integral_mono_Ioo G.q1 hψ.nice (Nice.const (B * mass ψ + mass ψ)) fun x hx =>
        le_sup hψ.nice hψ.var x (G.mem_hole ⟨hx.1.le, hx.2.le⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hHdef] at this
      linarith
    refine ⟨h1, G.nice_P hψ.nice, G.P_nonneg hψ.nonneg,
      (G.lasota_yorke hψ.nice hψ.nonneg hψ.var).mono ?_⟩
    have h2 : (B - θ * B - 2 * θ / ρ - B * (B + 1) * H) * mass ψ ≥ 0 :=
      mul_nonneg (by nlinarith) hm
    have h3 : B * (mass ψ - (B + 1) * H * mass ψ) ≤ B * mass (S.P ψ) := by gcongr
    linarith
  have hcone : ∀ k, Cone B (S.P^[k] φ) := by
    intro k
    induction k with
    | zero => exact hφ
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hstep _ ih).2
  set m : ℕ → ℝ := fun k => mass (S.P^[k] φ) with hmdef
  have hm0 : ∀ k, 0 ≤ m k := fun k => (hcone k).mass0
  have e0 : m 0 = mass φ := rfl
  have up : ∀ k, H * κ * m k ≤ m (k + n) - m (k + 1 + n) := by
    intro k
    have h1 := G.loss (G.nice_iter (hcone k).nice n) (G.nonneg_iter (hcone k).nonneg n)
      le_rfl G.q1 le_rfl (m := κ * m k) fun y hy =>
        hmin S θ ρ G hP hH1 _ (hcone k) y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [← hHdef, ← Function.iterate_succ_apply' S.P, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, show n.succ + k = k + 1 + n by omega, add_comm n k] at h1
    change m (k + 1 + n) ≤ m (k + n) - _ at h1
    linarith
  have lo : ∀ k, m k - m (k + 1) ≤ (B + 1) * H * m k := by
    intro k
    have := (hstep _ (hcone k)).1
    rw [← Function.iterate_succ_apply' S.P] at this
    change m k - _ ≤ m (k + 1) at this
    change _ ≤ (B + 1) * H * mass (S.P^[k] φ)
    linarith
  have hanti : m n ≤ m 0 := by
    have := G.mass_iter_le hφ.nice hφ.nonneg 0 n
    rwa [zero_add] at this
  have hHκ : 0 < H * κ := by positivity
  have hsum : ∀ N, ∑ k ∈ Finset.range N, m k ≤ 1 / κ * mass φ / H := by
    intro N
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => up k
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => m (k + n))] at h1
    simp only [zero_add] at h1
    have h2 : H * κ * ∑ k ∈ Finset.range N, m k ≤ mass φ := by linarith [hm0 (N + n)]
    rw [show 1 / κ * mass φ / H = mass φ / (H * κ) by field_simp, le_div_iff₀ hHκ]; linarith
  have hS : Summable m := summable_of_sum_range_le hm0 hsum
  refine ⟨hS, ?_, hS.tsum_le_of_sum_range_le hsum⟩
  have h1 : ∀ N, m 0 - m N ≤ (B + 1) * H * ∑' k, m k := by
    intro N
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => lo k
    rw [← Finset.mul_sum, Finset.sum_range_sub'] at h2
    exact h2.trans (by gcongr; exact hS.sum_le_tsum _ fun k _ => hm0 k)
  have h3 : m 0 - 0 ≤ (B + 1) * H * ∑' k, m k :=
    le_of_tendsto' (hS.tendsto_atTop_zero.const_sub _) h1
  rw [div_le_iff₀ hH, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  rw [e0] at h3; linarith

end Transfer
