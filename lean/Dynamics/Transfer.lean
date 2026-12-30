module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transfer operators of piecewise expanding interval maps with three full branches

This file does not mention the family `f_c`. A map of `(0,1)` minus a hole `[q₁, p₂]` is given by the
three inverse branches `σ i : [0,1] → [p i, q i]` and the weights `g i = 1/|S'|`. The variation of a
function is measured by a monotone function that dominates its increments.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace Transfer

/-- `K` dominates the increments of `φ` on `s`. -/
def Dom (K φ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → |φ y - φ x| ≤ K y - K x

/-- The variation of `φ` on `s` is at most `V`. -/
def VB (φ : ℝ → ℝ) (s : Set ℝ) (V : ℝ) : Prop :=
  ∃ K, Dom K φ s ∧ ∀ x ∈ s, 0 ≤ K x ∧ K x ≤ V

lemma Dom.mono_le {K φ : ℝ → ℝ} {s : Set ℝ} (h : Dom K φ s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) : K x ≤ K y := by
  have := (abs_nonneg _).trans (h x hx y hy hxy); linarith

lemma Dom.mono {K φ : ℝ → ℝ} {s t : Set ℝ} (h : Dom K φ s) (hts : t ⊆ s) : Dom K φ t :=
  fun x hx y hy => h x (hts hx) y (hts hy)

lemma VB.mono {φ : ℝ → ℝ} {s : Set ℝ} {V V' : ℝ} (h : VB φ s V) (hV : V ≤ V') : VB φ s V' := by
  obtain ⟨K, h1, h2⟩ := h
  exact ⟨K, h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.trans hV⟩⟩

lemma VB.add {φ ψ : ℝ → ℝ} {s : Set ℝ} {V W : ℝ} (h : VB φ s V) (k : VB ψ s W) :
    VB (fun x => φ x + ψ x) s (V + W) := by
  obtain ⟨K, h1, h2⟩ := h
  obtain ⟨M, k1, k2⟩ := k
  refine ⟨fun x => K x + M x, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have := h1 x hx y hy hxy; have := k1 x hx y hy hxy
    calc |φ y + ψ y - (φ x + ψ x)| = |(φ y - φ x) + (ψ y - ψ x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · have := h2 x hx; have := k2 x hx
    constructor <;> linarith

lemma VB.const (a : ℝ) (s : Set ℝ) : VB (fun _ => a) s 0 :=
  ⟨fun _ => 0, fun _ _ _ _ _ => by simp, fun _ _ => by simp⟩

lemma VB.smul {φ : ℝ → ℝ} {s : Set ℝ} {V : ℝ} (h : VB φ s V) {a : ℝ} (ha : 0 ≤ a) :
    VB (fun x => a * φ x) s (a * V) := by
  obtain ⟨K, h1, h2⟩ := h
  refine ⟨fun x => a * K x, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_nonneg ha, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h1 x hx y hy hxy) ha
  · exact ⟨mul_nonneg ha (h2 x hx).1, mul_le_mul_of_nonneg_left (h2 x hx).2 ha⟩

lemma VB.neg {φ : ℝ → ℝ} {s : Set ℝ} {V : ℝ} (h : VB φ s V) : VB (fun x => -φ x) s V := by
  obtain ⟨K, h1, h2⟩ := h
  refine ⟨K, fun x hx y hy hxy => ?_, h2⟩
  rw [show -φ y - -φ x = -(φ y - φ x) by ring, abs_neg]; exact h1 x hx y hy hxy

/-- Gluing at an inner point. -/
lemma VB.glue {φ : ℝ → ℝ} {s : Set ℝ} {k V W : ℝ} (hk : k ∈ s) (h : VB φ (s ∩ Iic k) V)
    (h' : VB φ (s ∩ Ici k) W) : VB φ s (V + W) := by
  obtain ⟨K, h1, h2⟩ := h
  obtain ⟨M, k1, k2⟩ := h'
  have hk1 : k ∈ s ∩ Iic k := ⟨hk, le_refl k⟩
  have hk2 : k ∈ s ∩ Ici k := ⟨hk, le_refl k⟩
  refine ⟨fun x => if x ≤ k then K x else K k + (M x - M k), fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · by_cases hy1 : y ≤ k
    · have hx1 := hxy.trans hy1
      simp only [hx1, hy1, ite_true]; exact h1 x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy
    · by_cases hx1 : x ≤ k
      · simp only [hx1, hy1, ite_true, ite_false]
        have e1 := h1 x ⟨hx, hx1⟩ k hk1 hx1
        have e2 := k1 k hk2 y ⟨hy, (not_le.mp hy1).le⟩ (not_le.mp hy1).le
        calc |φ y - φ x| = |(φ y - φ k) + (φ k - φ x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
      · simp only [hx1, hy1, ite_false]
        have := k1 x ⟨hx, (not_le.mp hx1).le⟩ y ⟨hy, (not_le.mp hy1).le⟩ hxy
        linarith
  · by_cases hx1 : x ≤ k
    · simp only [hx1, ite_true]
      have := h2 x ⟨hx, hx1⟩; have := k2 k hk2
      constructor <;> linarith
    · simp only [hx1, ite_false]
      have hx2 : x ∈ s ∩ Ici k := ⟨hx, (not_le.mp hx1).le⟩
      have := h2 k hk1; have := k2 x hx2; have := k2 k hk2
      have := Dom.mono_le k1 hk2 hx2 (not_le.mp hx1).le
      constructor <;> linarith

lemma VB.comp {φ σ : ℝ → ℝ} {s t : Set ℝ} {V : ℝ} (h : VB φ t V) (hm : MapsTo σ s t)
    (hσ : MonotoneOn σ s ∨ AntitoneOn σ s) : VB (fun y => φ (σ y)) s V := by
  obtain ⟨K, h1, h2⟩ := h
  rcases hσ with hσ | hσ
  · exact ⟨fun y => K (σ y), fun x hx y hy hxy => h1 _ (hm hx) _ (hm hy) (hσ hx hy hxy),
      fun x hx => h2 _ (hm hx)⟩
  · refine ⟨fun y => V - K (σ y), fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · rw [abs_sub_comm]
      have := h1 _ (hm hy) _ (hm hx) (hσ hx hy hxy); linarith
    · have := h2 _ (hm hx); constructor <;> linarith

/-- Bounded measurable functions. -/
def Nice (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∃ M, ∀ x, |φ x| ≤ M

lemma Nice.ii {φ : ℝ → ℝ} (h : Nice φ) (a b : ℝ) : IntervalIntegrable φ volume a b := by
  obtain ⟨h1, M, h2⟩ := h
  refine (intervalIntegrable_const (c := M)).mono_fun h1.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (h2 x).trans (le_abs_self M)

lemma Nice.const (a : ℝ) : Nice fun _ => a := ⟨measurable_const, |a|, fun _ => le_rfl⟩

lemma Nice.add {φ ψ : ℝ → ℝ} (h : Nice φ) (k : Nice ψ) : Nice fun x => φ x + ψ x := by
  obtain ⟨h1, M, h2⟩ := h
  obtain ⟨k1, N, k2⟩ := k
  exact ⟨h1.add k1, M + N, fun x => (abs_add_le _ _).trans (add_le_add (h2 x) (k2 x))⟩

lemma Nice.mul {φ ψ : ℝ → ℝ} (h : Nice φ) (k : Nice ψ) : Nice fun x => φ x * ψ x := by
  obtain ⟨h1, M, h2⟩ := h
  obtain ⟨k1, N, k2⟩ := k
  refine ⟨h1.mul k1, M * N, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h2 x) (k2 x) (abs_nonneg _) ((abs_nonneg _).trans (h2 x))

lemma Nice.smul {φ : ℝ → ℝ} (h : Nice φ) (a : ℝ) : Nice fun x => a * φ x := (Nice.const a).mul h

lemma Nice.sub {φ ψ : ℝ → ℝ} (h : Nice φ) (k : Nice ψ) : Nice fun x => φ x - ψ x := by
  have := h.add (k.smul (-1))
  simpa [sub_eq_add_neg] using this

lemma Nice.abs {φ : ℝ → ℝ} (h : Nice φ) : Nice fun x => |φ x| := by
  obtain ⟨h1, M, h2⟩ := h
  exact ⟨continuous_abs.measurable.comp h1, M, fun x => by rw [abs_abs]; exact h2 x⟩

lemma Nice.comp {φ σ : ℝ → ℝ} (h : Nice φ) (hσ : Measurable σ) : Nice fun x => φ (σ x) :=
  ⟨h.1.comp hσ, h.2.imp fun _ hM _ => hM _⟩

lemma Nice.indicator {φ : ℝ → ℝ} (h : Nice φ) {s : Set ℝ} (hs : MeasurableSet s) :
    Nice (s.indicator φ) := by
  obtain ⟨h1, M, h2⟩ := h
  refine ⟨h1.indicator hs, M, fun x => ?_⟩
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]; exact h2 x
  · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (h2 x)

/-- Integrals over `[a,b]` only see `(a,b)`. -/
lemma integral_mono_Ioo {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : Nice φ) (k : Nice ψ)
    (hle : ∀ x ∈ Ioo a b, φ x ≤ ψ x) : ∫ x in a..b, φ x ≤ ∫ x in a..b, ψ x :=
  intervalIntegral.integral_mono_on_of_le_Ioo hab (h.ii a b) (k.ii a b) hle

lemma integral_congr_Ioo {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Ioo a b, φ x = ψ x) : ∫ x in a..b, φ x = ∫ x in a..b, ψ x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hle

/-- A function is at most its variation plus its mean. -/
lemma le_mean {φ K : ℝ → ℝ} {s : Set ℝ} {a b A B : ℝ} (hab : a < b) (hs : Ioo a b ⊆ s)
    (hN : Nice φ) (hK : Dom K φ s) (hAB : ∀ x ∈ s, A ≤ K x ∧ K x ≤ B) {x : ℝ} (hx : x ∈ s) :
    φ x ≤ (B - A) + (b - a)⁻¹ * ∫ y in a..b, φ y := by
  have h1 : ∀ y ∈ Ioo a b, φ x - (B - A) ≤ φ y := by
    intro y hy
    have hy' := hs hy
    have := hAB x hx; have := hAB y hy'
    rcases le_total x y with h | h
    · have := hK x hx y hy' h
      have := abs_le.mp this; linarith
    · have := hK y hy' x hx h
      have := abs_le.mp this; linarith
  have h2 := integral_mono_Ioo hab.le (Nice.const _) hN h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : 0 < b - a := by linarith
  have : φ x - (B - A) ≤ (b - a)⁻¹ * ∫ y in a..b, φ y := by
    rw [inv_mul_eq_div, le_div_iff₀ h3]; linarith
  linarith

lemma VB.of_dom {K φ : ℝ → ℝ} {s : Set ℝ} {V : ℝ} (hV : 0 ≤ V) (h : Dom K φ s)
    (hK : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → K y - K x ≤ V) : VB φ s V := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨K, h, fun x hx => absurd hx (notMem_empty x)⟩
  have hbd : BddBelow (K '' s) := by
    refine ⟨K z - V, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x z with h1 | h1
    · have := hK x hx z hz h1; linarith
    · have := h.mono_le hz hx h1; linarith
  refine ⟨fun x => K x - sInf (K '' s), fun x hx y hy hxy => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have := h x hx y hy hxy; linarith
  · have := csInf_le hbd (mem_image_of_mem K hx); linarith
  · have : K x - V ≤ sInf (K '' s) := by
      refine le_csInf (Set.Nonempty.image K ⟨z, hz⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total x y with h1 | h1
      · have := h.mono_le hx hy h1; linarith
      · have := hK y hy x hx h1; linarith
    linarith

/-- On short pieces the weight `g` has supremum plus variation at most `θ`. -/
def Fine (g : ℝ → ℝ) (s : Set ℝ) (θ ρ : ℝ) : Prop :=
  ∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, y - x ≤ ρ) → ∃ G V : ℝ, 0 ≤ G ∧ 0 ≤ V ∧
    (∀ z ∈ t, g z ≤ G) ∧ VB g t V ∧ G + V ≤ θ

/-- The Lasota–Yorke estimate on one short piece. -/
lemma ly_one {g φ K : ℝ → ℝ} {θ ρ d : ℝ} (hg : ∀ x, 0 ≤ g x)
    (hd : 0 < d) (hdρ : d ≤ ρ) (hN : Nice φ) {s : Set ℝ} {a b A B : ℝ} (hbd : b - a = d)
    (hs1 : Ioo a b ⊆ s) (hs2 : s ⊆ Icc a b) (hF : Fine g s θ ρ) (hφ : ∀ x ∈ s, 0 ≤ φ x)
    (hK : Dom K φ s) (hAB : ∀ x ∈ s, A ≤ K x ∧ K x ≤ B) :
    VB (fun x => g x * φ x) s (θ * (B - A) + θ * (d⁻¹ * ∫ x in a..b, φ x)) := by
  have hab : a < b := by linarith
  have hm := fun x hx => le_mean hab hs1 hN hK hAB (x := x) hx
  rw [hbd] at hm
  set m := d⁻¹ * ∫ y in a..b, φ y with hmdef
  have hm0 : 0 ≤ m := by
    refine mul_nonneg (inv_nonneg.mpr hd.le) ?_
    have := integral_mono_Ioo hab.le (Nice.const 0) hN fun x hx => hφ x (hs1 hx)
    simpa using this
  obtain ⟨G, V, hG, hV, h1, ⟨M, h2, h3⟩, h4⟩ := hF s subset_rfl fun x hx y hy => by
    have := hs2 hx; have := hs2 hy
    linarith [this.2, (hs2 hx).1]
  have hBA : 0 ≤ B - A := by
    have := hAB ((a + b) / 2) (hs1 ⟨by linarith, by linarith⟩); linarith
  refine ⟨fun x => G * (K x - A) + ((B - A) + m) * M x, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have e1 := hK x hx y hy hxy
    have e2 := h2 x hx y hy hxy
    calc |g y * φ y - g x * φ x| = |g y * (φ y - φ x) + φ x * (g y - g x)| := by ring_nf
      _ ≤ |g y * (φ y - φ x)| + |φ x * (g y - g x)| := abs_add_le _ _
      _ = g y * |φ y - φ x| + φ x * |g y - g x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hg y), abs_of_nonneg (hφ x hx)]
      _ ≤ G * (K y - K x) + ((B - A) + m) * (M y - M x) :=
        add_le_add (mul_le_mul (h1 y hy) e1 (abs_nonneg _) hG)
          (mul_le_mul (hm x hx) e2 (abs_nonneg _) (by linarith))
      _ = _ := by ring
  · have e1 := hAB x hx
    have e2 := h3 x hx
    constructor
    · have : 0 ≤ K x - A := by linarith
      have := e2.1
      positivity
    · calc G * (K x - A) + ((B - A) + m) * M x ≤ G * (B - A) + ((B - A) + m) * V := by
            gcongr
            · exact e1.2
            · exact e2.2
        _ ≤ (G + V) * (B - A) + (G + V) * m := by nlinarith [mul_nonneg hG hm0]
        _ ≤ θ * (B - A) + θ * m := by gcongr

/-- The Lasota–Yorke estimate on one branch, by induction on the number of short pieces. -/
lemma ly_pieces {g φ K : ℝ → ℝ} {θ ρ d : ℝ} (hg : ∀ x, 0 ≤ g x)
    (hd : 0 < d) (hdρ : d ≤ ρ) (hN : Nice φ) :
    ∀ (n : ℕ) (s : Set ℝ) (a b A B : ℝ), b = a + (n + 1) * d → Ioo a b ⊆ s → s ⊆ Icc a b →
      Fine g s θ ρ → (∀ x ∈ s, 0 ≤ φ x) → Dom K φ s →
      (∀ x ∈ s, A ≤ K x ∧ K x ≤ B) →
      VB (fun x => g x * φ x) s (θ * (B - A) + θ * (d⁻¹ * ∫ x in a..b, φ x)) := by
  intro n
  induction n with
  | zero =>
    intro s a b A B hb hs1 hs2 hF hφ hK hAB
    exact ly_one hg hd hdρ hN (by rw [hb]; push_cast; ring) hs1 hs2 hF hφ hK hAB
  | succ n ih =>
    intro s a b A B hb hs1 hs2 hF hφ hK hAB
    obtain ⟨k, hk⟩ : ∃ k, k = a + d := ⟨_, rfl⟩
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hkb : k < b := by rw [hb, hk]; push_cast; nlinarith
    have hak : a < k := by linarith
    have hks : k ∈ s := hs1 ⟨hak, hkb⟩
    have hF' : ∀ t ⊆ s, Fine g t θ ρ := fun t ht t' ht' => hF t' (ht'.trans ht)
    -- the first piece
    have p1 := ly_one hg hd hdρ hN (s := s ∩ Iic k) (a := a) (b := k) (A := A) (B := K k)
      (by rw [hk]; ring) (fun x hx => ⟨hs1 ⟨hx.1, hx.2.trans hkb⟩, hx.2.le⟩)
      (fun x hx => ⟨(hs2 hx.1).1, hx.2⟩) (hF' _ inter_subset_left) (fun x hx => hφ x hx.1)
      (hK.mono inter_subset_left)
      (fun x hx => ⟨(hAB x hx.1).1, hK.mono_le hx.1 hks hx.2⟩)
    have p2 := ih (s ∩ Ici k) k b (K k) B (by rw [hb, hk]; push_cast; ring)
      (fun x hx => ⟨hs1 ⟨hak.trans hx.1, hx.2⟩, hx.1.le⟩) (fun x hx => ⟨hx.2, (hs2 hx.1).2⟩)
      (hF' _ inter_subset_left) (fun x hx => hφ x hx.1) (hK.mono inter_subset_left)
      (fun x hx => ⟨hK.mono_le hks hx.1 hx.2, (hAB x hx.1).2⟩)
    refine (VB.glue hks p1 p2).mono (le_of_eq ?_)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hN.ii a k) (hN.ii k b)]
    ring

/-- The Lasota–Yorke estimate on one branch. -/
lemma ly_branch {g φ K : ℝ → ℝ} {θ ρ : ℝ} (hg : ∀ x, 0 ≤ g x) (hθ : 0 ≤ θ)
    (hρ : 0 < ρ) (hN : Nice φ) {p q A B : ℝ} (hpq : ρ / 2 ≤ q - p) (hF : Fine g (Ioo p q) θ ρ)
    (hφ : ∀ x ∈ Ioo p q, 0 ≤ φ x) (hK : Dom K φ (Ioo p q))
    (hAB : ∀ x ∈ Ioo p q, A ≤ K x ∧ K x ≤ B) :
    VB (fun x => g x * φ x) (Ioo p q) (θ * (B - A) + 2 * θ / ρ * ∫ x in p..q, φ x) := by
  have hl : 0 < q - p := by linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (q - p) / (n + 1) ≤ ρ ∧ ρ / 2 ≤ (q - p) / (n + 1) := by
    refine ⟨⌊(q - p) / ρ⌋₊, ?_, ?_⟩
    · have h1 := Nat.lt_floor_add_one ((q - p) / ρ)
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hρ] at h1; linarith
    · have h1 := Nat.floor_le (show 0 ≤ (q - p) / ρ by positivity)
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hρ] at h1
      rcases Nat.eq_zero_or_pos ⌊(q - p) / ρ⌋₊ with h0 | h0
      · rw [h0]; push_cast; linarith
      · have : (1 : ℝ) ≤ ⌊(q - p) / ρ⌋₊ := by exact_mod_cast h0
        nlinarith
  have hd : 0 < (q - p) / (n + 1 : ℝ) := by positivity
  refine (ly_pieces hg hd hn1 hN n (Ioo p q) p q A B (by field_simp; ring) subset_rfl
    Ioo_subset_Icc_self hF hφ hK hAB).mono ?_
  have h0 : 0 ≤ ∫ x in p..q, φ x := by
    have := integral_mono_Ioo (by linarith : p ≤ q) (Nice.const 0) hN hφ
    simpa using this
  have h1 : ((q - p) / (n + 1 : ℝ))⁻¹ ≤ 2 / ρ := by
    rw [show 2 / ρ = (ρ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) hn2
  have : θ * (((q - p) / (n + 1 : ℝ))⁻¹ * ∫ x in p..q, φ x) ≤ θ * (2 / ρ * ∫ x in p..q, φ x) := by
    gcongr
  calc _ ≤ θ * (B - A) + θ * (2 / ρ * ∫ x in p..q, φ x) := by linarith
    _ = _ := by ring

/-! ### Systems of three full branches -/

/-- Inverse branches `σ i : [0,1] → [p i, q i]` and weights `g i` on `(p i, q i)`. -/
structure Sys where
  p : Fin 3 → ℝ
  q : Fin 3 → ℝ
  σ : Fin 3 → ℝ → ℝ
  g : Fin 3 → ℝ → ℝ

/-- The standing assumptions, with contraction rate `r`, and `θ`, `ρ` for the weights. -/
structure Good (S : Sys) (r θ ρ : ℝ) : Prop where
  p0 : S.p 0 = 0
  q0 : S.q 0 = S.p 1
  q1 : S.q 1 ≤ S.p 2
  q2 : S.q 2 = 1
  len : ∀ i, ρ / 2 ≤ S.q i - S.p i
  maps : ∀ i, MapsTo (S.σ i) (Icc 0 1) (Icc (S.p i) (S.q i))
  mapsO : ∀ i, MapsTo (S.σ i) (Ioo 0 1) (Ioo (S.p i) (S.q i))
  surj : ∀ i, SurjOn (S.σ i) (Icc 0 1) (Icc (S.p i) (S.q i))
  mono : ∀ i, MonotoneOn (S.σ i) (Ioo 0 1) ∨ AntitoneOn (S.σ i) (Ioo 0 1)
  contr : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |S.σ i x - S.σ i y| ≤ r * |x - y|
  fix0 : S.σ 0 0 = 0
  top : S.σ 2 0 = S.p 2
  mσ : ∀ i, Measurable (S.σ i)
  mg : ∀ i, Measurable (S.g i)
  g0 : ∀ i x, 0 ≤ S.g i x
  g1 : ∀ i x, S.g i x ≤ 1
  cv : ∀ i φ, Nice φ → ∫ y in (0 : ℝ)..1, S.g i (S.σ i y) * φ (S.σ i y) = ∫ x in S.p i..S.q i, φ x
  fine : ∀ i, Fine (S.g i) (Ioo (S.p i) (S.q i)) θ ρ
  r0 : 0 ≤ r
  r1 : r < 1
  θ0 : 0 ≤ θ
  θ1 : θ < 1
  ρ0 : 0 < ρ

/-- The transfer operator. -/
def Sys.P (S : Sys) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i, S.g i (S.σ i y) * φ (S.σ i y)

/-- The mass on `[0,1]`. -/
def mass (φ : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, φ x

namespace Good

variable {S : Sys} {r θ ρ : ℝ} (G : Good S r θ ρ)
include G

lemma lt (i) : S.p i < S.q i := by linarith [G.len i, G.ρ0]

lemma order : 0 < S.q 0 ∧ S.q 0 < S.q 1 ∧ S.p 2 < 1 := by
  have h0 := G.lt 0; have h1 := G.lt 1; have h2 := G.lt 2
  rw [G.p0] at h0; rw [← G.q0] at h1; rw [G.q2] at h2
  exact ⟨h0, h1, h2⟩

lemma sub (i) : Icc (S.p i) (S.q i) ⊆ Icc 0 1 := by
  obtain ⟨h0, h1, h2⟩ := G.order
  have h3 := G.q1
  have : 0 ≤ S.p i ∧ S.q i ≤ 1 := by
    fin_cases i
    · exact ⟨G.p0.ge, by simp; linarith⟩
    · exact ⟨by simp; rw [← G.q0]; linarith, by simp; linarith⟩
    · exact ⟨by simp; linarith, G.q2.le⟩
  exact Icc_subset_Icc this.1 this.2

lemma subO (i) : Ioo (S.p i) (S.q i) ⊆ Ioo 0 1 := by
  have := G.sub i
  have h1 := this (left_mem_Icc.mpr (G.lt i).le)
  have h2 := this (right_mem_Icc.mpr (G.lt i).le)
  exact Ioo_subset_Ioo h1.1 h2.2

lemma mI (i) : MapsTo (S.σ i) (Ioo 0 1) (Ioo 0 1) := fun _ hy => G.subO i (G.mapsO i hy)
lemma mC (i) : MapsTo (S.σ i) (Icc 0 1) (Icc 0 1) := fun _ hy => G.sub i (G.maps i hy)

lemma nice_g (i) : Nice (S.g i) :=
  ⟨G.mg i, 1, fun x => by rw [abs_of_nonneg (G.g0 i x)]; exact G.g1 i x⟩

lemma nice_term {φ : ℝ → ℝ} (h : Nice φ) (i) : Nice fun y => S.g i (S.σ i y) * φ (S.σ i y) :=
  ((G.nice_g i).mul h).comp (G.mσ i)

omit G in
lemma P_eq (φ : ℝ → ℝ) : S.P φ = fun y => S.g 0 (S.σ 0 y) * φ (S.σ 0 y) +
    S.g 1 (S.σ 1 y) * φ (S.σ 1 y) + S.g 2 (S.σ 2 y) * φ (S.σ 2 y) := by
  funext y; unfold Sys.P; rw [Fin.sum_univ_three]

lemma nice_P {φ : ℝ → ℝ} (h : Nice φ) : Nice (S.P φ) := by
  rw [Good.P_eq]
  exact ((G.nice_term h 0).add (G.nice_term h 1)).add (G.nice_term h 2)

lemma mass_P {φ : ℝ → ℝ} (h : Nice φ) :
    mass (S.P φ) = mass φ - ∫ x in S.q 1..S.p 2, φ x := by
  unfold mass
  rw [Good.P_eq]
  rw [intervalIntegral.integral_add (((G.nice_term h 0).add (G.nice_term h 1)).ii _ _)
    ((G.nice_term h 2).ii _ _), intervalIntegral.integral_add ((G.nice_term h 0).ii _ _)
    ((G.nice_term h 1).ii _ _), G.cv 0 φ h, G.cv 1 φ h, G.cv 2 φ h, G.p0, G.q0, G.q2]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (h.ii 0 (S.p 1)) (h.ii (S.p 1) (S.q 1))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (h.ii 0 (S.q 1)) (h.ii (S.q 1) (S.p 2))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (h.ii 0 (S.p 2)) (h.ii (S.p 2) 1)
  linarith

lemma P_nonneg {φ : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ S.P φ x :=
  fun _ hx => Finset.sum_nonneg fun i _ => mul_nonneg (G.g0 i _) (h _ (G.mI i hx))

/-- **Lemma 10** (Lasota–Yorke). -/
theorem lasota_yorke {φ : ℝ → ℝ} {V : ℝ} (hN : Nice φ) (h0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x)
    (hV : VB φ (Ioo 0 1) V) : VB (S.P φ) (Ioo 0 1) (θ * V + 2 * θ / ρ * mass φ) := by
  obtain ⟨K, h1, h2⟩ := hV
  obtain ⟨o0, o1, o2⟩ := G.order
  have o3 := G.q1
  have m1 : S.q 0 ∈ Ioo (0 : ℝ) 1 := ⟨o0, by linarith⟩
  have m2 : S.q 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : S.p 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have key : ∀ i A B, (∀ x ∈ Ioo (S.p i) (S.q i), A ≤ K x ∧ K x ≤ B) →
      VB (fun y => S.g i (S.σ i y) * φ (S.σ i y)) (Ioo 0 1)
        (θ * (B - A) + 2 * θ / ρ * ∫ x in S.p i..S.q i, φ x) := fun i A B hAB =>
    (ly_branch (G.g0 i) G.θ0 G.ρ0 hN (G.len i) (G.fine i) (fun x hx => h0 x (G.subO i hx))
      (h1.mono (G.subO i)) hAB).comp (G.mapsO i) (G.mono i)
  have k0 := key 0 0 (K (S.q 0)) fun x hx => by
    have hx' := G.subO 0 hx
    exact ⟨(h2 x hx').1, h1.mono_le hx' m1 hx.2.le⟩
  have k1 := key 1 (K (S.q 0)) (K (S.q 1)) fun x hx => by
    have hx' := G.subO 1 hx
    exact ⟨h1.mono_le m1 hx' (by rw [G.q0]; exact hx.1.le), h1.mono_le hx' m2 hx.2.le⟩
  have k2 := key 2 (K (S.p 2)) V fun x hx => by
    have hx' := G.subO 2 hx
    exact ⟨h1.mono_le m3 hx' hx.1.le, (h2 x hx').2⟩
  rw [Good.P_eq]
  refine ((k0.add k1).add k2).mono ?_
  have e1 := G.mass_P hN
  have e2 : 0 ≤ ∫ x in S.q 1..S.p 2, φ x := by
    have := integral_mono_Ioo o3 (Nice.const 0) hN fun x hx =>
      h0 x ⟨m2.1.trans hx.1, hx.2.trans m3.2⟩
    simpa using this
  have e3 : mass (S.P φ) = (∫ x in S.p 0..S.q 0, φ x) + (∫ x in S.p 1..S.q 1, φ x) +
      ∫ x in S.p 2..S.q 2, φ x := by
    unfold mass
    rw [Good.P_eq, intervalIntegral.integral_add (((G.nice_term hN 0).add (G.nice_term hN 1)).ii _ _)
      ((G.nice_term hN 2).ii _ _), intervalIntegral.integral_add ((G.nice_term hN 0).ii _ _)
      ((G.nice_term hN 1).ii _ _), G.cv 0 φ hN, G.cv 1 φ hN, G.cv 2 φ hN]
  have e4 := h1.mono_le m2 m3 o3
  have hθ := G.θ0; have hρ := G.ρ0
  have e5 : 0 ≤ 2 * θ / ρ := by positivity
  have e6 : 2 * θ / ρ * mass (S.P φ) ≤ 2 * θ / ρ * mass φ := by gcongr; linarith
  rw [e3] at e6
  nlinarith [mul_nonneg hθ (sub_nonneg.mpr e4)]

end Good

end Transfer
