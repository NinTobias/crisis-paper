module

public import Dynamics.Factors

/-!
# The weight `1/|S'|` for `t > 1`: uniform regularity
-/

@[expose] public section

open Real Set Transfer

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t : ℝ}

/-- Parameters `c ∈ [cm, c*]` together with their `2`-cycles. -/
structure Idx (w t₀ cs cm : ℝ) where
  c : ℝ
  a : ℝ
  b : ℝ
  sub : Sub w t₀ cs c a b
  le : cm ≤ c

/-- The expanding coordinate. -/
def eta (b t : ℝ) : ℝ := √(1 - b / t)

/-- The coordinate as a family. -/
def ee (i : Idx w t₀ cs cm) (t : ℝ) : ℝ := eta i.b t

namespace Idx

variable (i : Idx w t₀ cs cm)

lemma b_pos : 0 < i.b := by linarith [i.sub.b_ge]

lemma mono_e : MonotoneOn (ee i) (Ici i.b) := by
  intro x hx y hy hxy
  have := i.b_pos
  have hx0 : 0 < x := this.trans_le hx
  exact sqrt_le_sqrt (by gcongr)

lemma e_sq {t : ℝ} (ht : i.b ≤ t) : ee i t ^ 2 = 1 - i.b / t := by
  have := i.b_pos
  refine sq_sqrt (sub_nonneg.mpr ?_)
  rw [div_le_one (this.trans_le ht)]; exact ht

lemma e_le_one {t : ℝ} (ht : i.b ≤ t) : ee i t ≤ 1 := by
  have := i.b_pos
  have ht0 : 0 < t := this.trans_le ht
  have h : 0 ≤ i.b / t := by positivity
  exact (sqrt_le_sqrt (by linarith : 1 - i.b / t ≤ 1)).trans sqrt_one.le

end Idx

lemma ctl_ee {D : Idx w t₀ cs cm → Set ℝ} (hD : ∀ i, D i ⊆ Ici i.b) : Ctl ee D := by
  refine ⟨3, by norm_num, fun i x hx y hy hxy => ?_⟩
  have hb := i.b_pos
  have hx1 : i.b ≤ x := hD i hx
  have hy1 : i.b ≤ y := hD i hy
  have hx0 : 0 < x := hb.trans_le hx1
  have hy0 : 0 < y := hb.trans_le hy1
  have h1 := i.e_sq hx1
  have h2 := i.e_sq hy1
  have h3 := i.mono_e hx1 hy1 hxy
  have h4 := i.e_le_one hx1
  have h5 := i.e_le_one hy1
  have hb1 := i.sub.b_ge
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hx0 hxy))]
  have h6 : i.b * (1 / x - 1 / y) = (ee i y - ee i x) * (ee i y + ee i x) := by
    have e1 : i.b / x = 1 - ee i x ^ 2 := by linarith
    have e2 : i.b / y = 1 - ee i y ^ 2 := by linarith
    calc i.b * (1 / x - 1 / y) = i.b / x - i.b / y := by ring
      _ = _ := by rw [e1, e2]; ring
  have h7 : (ee i y - ee i x) * (ee i y + ee i x) ≤ (ee i y - ee i x) * 2 := by
    have : 0 ≤ ee i y - ee i x := by linarith
    gcongr; linarith
  have h8 : 0 ≤ 1 / x - 1 / y := sub_nonneg.mpr (one_div_le_one_div_of_le hx0 hxy)
  nlinarith

/-! ### Fine families -/

/-- `Fine` with lengths measured by `e`. -/
def FineE (e g : ℝ → ℝ) (s : Set ℝ) (θ ρ : ℝ) : Prop :=
  ∀ N ⊆ s, (∀ x ∈ N, ∀ y ∈ N, x ≤ y → e y - e x ≤ ρ) → ∃ G V : ℝ, 0 ≤ G ∧ 0 ≤ V ∧
    (∀ z ∈ N, g z ≤ G) ∧ VB g N V ∧ G + V ≤ θ

lemma Reg.vb {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ} {F : ι → ℝ → ℝ} (h : Reg e D F) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ > 0, ∀ i, ∀ N ⊆ D i, (∀ x ∈ N, ∀ y ∈ N, x ≤ y → e i y - e i x ≤ ρ) →
      VB (F i) N ε := by
  obtain ⟨⟨K, k1, k2⟩, -⟩ := h
  obtain ⟨ρ, hρ, h1⟩ := k2 ε hε
  exact ⟨ρ, hρ, fun i N hN hd => VB.of_dom hε.le ((k1 i).mono hN) fun x hx y hy hxy =>
    h1 i x (hN hx) y (hN hy) hxy (hd x hx y hy hxy)⟩

lemma fine_of_reg {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ} {F : ι → ℝ → ℝ} (h : Reg e D F)
    {G θ : ℝ} (hG : 0 ≤ G) (hθ : G < θ) (hF : ∀ i, ∀ x ∈ D i, F i x ≤ G) :
    ∃ ρ > 0, ∀ i, FineE (e i) (F i) (D i) θ ρ := by
  obtain ⟨ρ, hρ, h1⟩ := Reg.vb h (sub_pos.mpr hθ)
  exact ⟨ρ, hρ, fun i N hN hd => ⟨G, θ - G, hG, (sub_pos.mpr hθ).le, fun z hz => hF i z (hN hz),
    h1 i N hN hd, by linarith⟩⟩

lemma FineE.mono {e g : ℝ → ℝ} {s : Set ℝ} {θ ρ θ' ρ' : ℝ} (h : FineE e g s θ ρ) (hθ : θ ≤ θ')
    (hρ : ρ' ≤ ρ) : FineE e g s θ' ρ' := fun N hN hd => by
  obtain ⟨G, V, h0, h0', h1, h2, h3⟩ := h N hN fun x hx y hy hxy => (hd x hx y hy hxy).trans hρ
  exact ⟨G, V, h0, h0', h1, h2, h3.trans hθ⟩

lemma VB.union {g : ℝ → ℝ} {N : Set ℝ} {k V W : ℝ} (h : VB g (insert k (N ∩ Iic k)) V)
    (h' : VB g (insert k (N ∩ Ici k)) W) : VB g N (V + W) := by
  have e1 : insert k N ∩ Iic k ⊆ insert k (N ∩ Iic k) := by
    rintro x ⟨hx | hx, hx'⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hx'⟩
  have e2 : insert k N ∩ Ici k ⊆ insert k (N ∩ Ici k) := by
    rintro x ⟨hx | hx, hx'⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hx'⟩
  have sm : ∀ {s t : Set ℝ} {U}, s ⊆ t → VB g t U → VB g s U := fun hs ⟨K, k1, k2⟩ =>
    ⟨K, k1.mono hs, fun x hx => k2 x (hs hx)⟩
  exact sm (subset_insert k N) (VB.glue (mem_insert k N) (sm e1 h) (sm e2 h'))

/-- Gluing a fine part and a regular part at an inner point `k`. -/
lemma FineE.glue {e g : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected) (he : MonotoneOn e s) {k θ ε ρ : ℝ}
    (hε : 0 ≤ ε) {s₁ s₂ : Set ℝ} (hs₁ : (s₁ = s ∩ Iic k ∧ s₂ = s ∩ Ici k) ∨ (s₁ = s ∩ Ici k ∧ s₂ = s ∩ Iic k))
    (h : FineE e g s₁ θ ρ) (hθ : ε ≤ θ)
    (h' : ∀ N ⊆ s₂, (∀ x ∈ N, ∀ y ∈ N, x ≤ y → e y - e x ≤ ρ) → VB g N ε)
    (hsup : ∀ x ∈ s₂, g x ≤ θ - ε) : FineE e g s (θ + 2 * ε) ρ := by
  intro N hN hd
  by_cases h1 : N ⊆ s₁
  · obtain ⟨G, V, h0, h0', h1, h2, h3⟩ := h N h1 hd
    exact ⟨G, V, h0, h0', h1, h2, by linarith⟩
  by_cases h2 : N ⊆ s₂
  · exact ⟨θ - ε, ε, by linarith, hε, fun z hz => hsup z (h2 hz), h' N h2 hd, by linarith⟩
  -- otherwise `k` lies between two points of `N`
  obtain ⟨u, hu, v, hv, huk, hkv⟩ : ∃ u ∈ N, ∃ v ∈ N, u ≤ k ∧ k ≤ v := by
    rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [not_subset] at h1 h2
      obtain ⟨x, hx, hx'⟩ := h1
      obtain ⟨y, hy, hy'⟩ := h2
      have hx'' := fun h => hx' ⟨hN hx, h⟩
      have hy'' := fun h => hy' ⟨hN hy, h⟩
      simp only [mem_Iic, mem_Ici] at hx'' hy''
      first
        | exact ⟨y, hy, x, hx, (not_le.mp hy'').le, (not_le.mp hx'').le⟩
        | exact ⟨x, hx, y, hy, (not_le.mp hx'').le, (not_le.mp hy'').le⟩
  have hks : k ∈ s := hs.out (hN hu) (hN hv) ⟨huk, hkv⟩
  have hd' : ∀ x ∈ insert k N, ∀ y ∈ insert k N, x ≤ y → e y - e x ≤ ρ := by
    have a1 : ∀ x ∈ N, x ≤ k → e k - e x ≤ ρ := fun x hx hxk => by
      have := hd x hx v hv (hxk.trans hkv); have := he hks (hN hv) hkv; linarith
    have a2 : ∀ y ∈ N, k ≤ y → e y - e k ≤ ρ := fun y hy hky => by
      have := hd u hu y hy (huk.trans hky); have := he (hN hu) hks huk; linarith
    have hρ0 : 0 ≤ ρ := by simpa using hd u hu u hu le_rfl
    rintro x (rfl | hx) y (rfl | hy) hxy
    · simpa using hρ0
    · exact a2 y hy hxy
    · exact a1 x hx hxy
    · exact hd x hx y hy hxy
  have sub1 : ∀ T, insert k (N ∩ T) ⊆ insert k N := fun T =>
    insert_subset_insert inter_subset_left
  have key : ∀ T₁ T₂, s₁ = s ∩ T₁ → s₂ = s ∩ T₂ → k ∈ T₁ → k ∈ T₂ → (∀ x, x ∈ T₁ ∨ x ∈ T₂) →
      ∃ G V : ℝ, 0 ≤ G ∧ 0 ≤ V ∧ (∀ z ∈ N, g z ≤ G + ε) ∧ VB g (insert k (N ∩ T₁)) V ∧
        VB g (insert k (N ∩ T₂)) ε ∧ G + V ≤ θ := by
    intro T₁ T₂ e1 e2 m1 m2 hT
    have i1 : insert k (N ∩ T₁) ⊆ s₁ := by
      rw [e1]; rintro x (rfl | hx)
      · exact ⟨hks, m1⟩
      · exact ⟨hN hx.1, hx.2⟩
    have i2 : insert k (N ∩ T₂) ⊆ s₂ := by
      rw [e2]; rintro x (rfl | hx)
      · exact ⟨hks, m2⟩
      · exact ⟨hN hx.1, hx.2⟩
    obtain ⟨G, V, h0, h0', h1, h2, h3⟩ := h _ i1 fun x hx y hy => hd' x (sub1 _ hx) y (sub1 _ hy)
    have h4 := h' _ i2 fun x hx y hy => hd' x (sub1 _ hx) y (sub1 _ hy)
    refine ⟨G, V, h0, h0', fun z hz => ?_, h2, h4, h3⟩
    rcases hT z with hz' | hz'
    · linarith [h1 z (Or.inr ⟨hz, hz'⟩)]
    · obtain ⟨K, k1, k2⟩ := h4
      have b1 := k2 z (Or.inr ⟨hz, hz'⟩)
      have b2 := k2 k (Or.inl rfl)
      have b3 := h1 k (Or.inl rfl)
      rcases le_total z k with q | q
      · have := abs_le.mp (k1 z (Or.inr ⟨hz, hz'⟩) k (Or.inl rfl) q); linarith
      · have := abs_le.mp (k1 k (Or.inl rfl) z (Or.inr ⟨hz, hz'⟩) q); linarith
  rcases hs₁ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨G, V, h0, h0', h1, h2, h3, h4⟩ := key _ _ e1 e2 (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl)
      fun x => le_total x k
    exact ⟨G + ε, V + ε, by linarith, by linarith, h1, VB.union h2 h3, by linarith⟩
  · obtain ⟨G, V, h0, h0', h1, h2, h3, h4⟩ := key _ _ e1 e2 (mem_Ici.mpr le_rfl) (mem_Iic.mpr le_rfl)
      fun x => (le_total x k).symm
    exact ⟨G + ε, ε + V, by linarith, by linarith, h1, VB.union h3 h2, by linarith⟩

/-- Gluing regular families. -/
lemma Reg.glue {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ} {F : ι → ℝ → ℝ}
    (hD : ∀ i, (D i).OrdConnected) (he : ∀ i, MonotoneOn (e i) (D i)) (k : ℝ)
    (h : Reg e (fun i => D i ∩ Iic k) F) (h' : Reg e (fun i => D i ∩ Ici k) F) : Reg e D F := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  obtain ⟨⟨K', k1', k2'⟩, M', hM', m1'⟩ := h'
  have hk : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, x ≤ k → k < y → k ∈ D i := fun i x hx y hy h1 h2 =>
    (hD i).out hx hy ⟨h1, h2.le⟩
  refine ⟨⟨fun i x => if x ≤ k then K i x else K i k + (K' i x - K' i k), fun i x hx y hy hxy => ?_,
    fun ε hε => ?_⟩, max M M', le_max_of_le_left hM, fun i x hx => ?_⟩
  · by_cases hy1 : y ≤ k
    · have hx1 := hxy.trans hy1
      simp only [hx1, hy1, ite_true]; exact k1 i x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy
    · have hy2 := not_le.mp hy1
      by_cases hx1 : x ≤ k
      · simp only [hx1, hy1, ite_true, ite_false]
        have hkD := hk i x hx y hy hx1 hy2
        have e1 := k1 i x ⟨hx, hx1⟩ k ⟨hkD, mem_Iic.mpr le_rfl⟩ hx1
        have e2 := k1' i k ⟨hkD, mem_Ici.mpr le_rfl⟩ y ⟨hy, hy2.le⟩ hy2.le
        calc |F i y - F i x| = |(F i y - F i k) + (F i k - F i x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
      · simp only [hx1, hy1, ite_false]
        have := k1' i x ⟨hx, (not_le.mp hx1).le⟩ y ⟨hy, hy2.le⟩ hxy
        linarith
  · obtain ⟨ρ, hρ, r1⟩ := k2 (ε / 2) (by positivity)
    obtain ⟨ρ', hρ', r1'⟩ := k2' (ε / 2) (by positivity)
    refine ⟨min ρ ρ', lt_min hρ hρ', fun i x hx y hy hxy hd => ?_⟩
    have d1 := hd.trans (min_le_left _ _); have d2 := hd.trans (min_le_right _ _)
    by_cases hy1 : y ≤ k
    · have hx1 := hxy.trans hy1
      simp only [hx1, hy1, ite_true]
      linarith [r1 i x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy d1]
    · have hy2 := not_le.mp hy1
      by_cases hx1 : x ≤ k
      · simp only [hx1, hy1, ite_true, ite_false]
        have hkD := hk i x hx y hy hx1 hy2
        have m1 := he i hx hkD hx1; have m2 := he i hkD hy hy2.le
        have e1 := r1 i x ⟨hx, hx1⟩ k ⟨hkD, mem_Iic.mpr le_rfl⟩ hx1 (by linarith)
        have e2 := r1' i k ⟨hkD, mem_Ici.mpr le_rfl⟩ y ⟨hy, hy2.le⟩ hy2.le (by linarith)
        linarith
      · simp only [hx1, hy1, ite_false]
        linarith [r1' i x ⟨hx, (not_le.mp hx1).le⟩ y ⟨hy, hy2.le⟩ hxy d2]
  · rcases le_total x k with h | h
    · exact (m1 i x ⟨hx, h⟩).trans (le_max_left _ _)
    · exact (m1' i x ⟨hx, h⟩).trans (le_max_right _ _)

end Crisis
