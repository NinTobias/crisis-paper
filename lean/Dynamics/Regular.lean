module

public import Dynamics.Transfer
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Families of functions whose variation on short intervals is uniformly small

The members of a family `F i` are functions on sets `D i`. Lengths are measured by a coordinate
`e i`. The class is closed under sums, products and Lipschitz functions, and it contains bounded
continuous monotone functions that do not depend on `i`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace Transfer

variable {ι : Type*} {e : ι → ℝ → ℝ} {D : ι → Set ℝ} {F F' : ι → ℝ → ℝ}

/-- Uniformly small variation on short intervals, and a uniform bound. -/
structure Reg (e : ι → ℝ → ℝ) (D : ι → Set ℝ) (F : ι → ℝ → ℝ) : Prop where
  small : ∃ K : ι → ℝ → ℝ, (∀ i, Dom (K i) (F i) (D i)) ∧ ∀ ε > 0, ∃ ρ > 0, ∀ i,
    ∀ x ∈ D i, ∀ y ∈ D i, x ≤ y → e i y - e i x ≤ ρ → K i y - K i x ≤ ε
  bdd : ∃ M, 0 ≤ M ∧ ∀ i, ∀ x ∈ D i, |F i x| ≤ M

namespace Reg

lemma const {a : ι → ℝ} {M : ℝ} (h : ∀ i, |a i| ≤ M) : Reg e D fun i _ => a i :=
  ⟨⟨fun _ _ => 0, fun _ _ _ _ _ _ => by simp, fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ _ => by
    simpa using hε.le⟩⟩, |M|, abs_nonneg _, fun i _ _ => (h i).trans (le_abs_self M)⟩

lemma add (h : Reg e D F) (h' : Reg e D F') : Reg e D fun i x => F i x + F' i x := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  obtain ⟨⟨K', k1', k2'⟩, M', hM', m1'⟩ := h'
  refine ⟨⟨fun i x => K i x + K' i x, fun i x hx y hy hxy => ?_, fun ε hε => ?_⟩, M + M',
    by positivity, fun i x hx => (abs_add_le _ _).trans (add_le_add (m1 i x hx) (m1' i x hx))⟩
  · calc |F i y + F' i y - (F i x + F' i x)| = |(F i y - F i x) + (F' i y - F' i x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith [k1 i x hx y hy hxy, k1' i x hx y hy hxy]
  · obtain ⟨ρ, hρ, r1⟩ := k2 (ε / 2) (by positivity)
    obtain ⟨ρ', hρ', r1'⟩ := k2' (ε / 2) (by positivity)
    refine ⟨min ρ ρ', lt_min hρ hρ', fun i x hx y hy hxy he => ?_⟩
    linarith [r1 i x hx y hy hxy (he.trans (min_le_left _ _)),
      r1' i x hx y hy hxy (he.trans (min_le_right _ _))]

lemma mul (h : Reg e D F) (h' : Reg e D F') : Reg e D fun i x => F i x * F' i x := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  obtain ⟨⟨K', k1', k2'⟩, M', hM', m1'⟩ := h'
  refine ⟨⟨fun i x => M' * K i x + M * K' i x, fun i x hx y hy hxy => ?_, fun ε hε => ?_⟩, M * M',
    by positivity, fun i x hx => ?_⟩
  · calc |F i y * F' i y - F i x * F' i x| = |F' i y * (F i y - F i x) + F i x * (F' i y - F' i x)| := by
          ring_nf
      _ ≤ |F' i y * (F i y - F i x)| + |F i x * (F' i y - F' i x)| := abs_add_le _ _
      _ = |F' i y| * |F i y - F i x| + |F i x| * |F' i y - F' i x| := by rw [abs_mul, abs_mul]
      _ ≤ M' * (K i y - K i x) + M * (K' i y - K' i x) :=
          add_le_add (mul_le_mul (m1' i y hy) (k1 i x hx y hy hxy) (abs_nonneg _) hM')
            (mul_le_mul (m1 i x hx) (k1' i x hx y hy hxy) (abs_nonneg _) hM)
      _ = _ := by ring
  · obtain ⟨ρ, hρ, r1⟩ := k2 (ε / (2 * (M' + 1))) (by positivity)
    obtain ⟨ρ', hρ', r1'⟩ := k2' (ε / (2 * (M + 1))) (by positivity)
    refine ⟨min ρ ρ', lt_min hρ hρ', fun i x hx y hy hxy he => ?_⟩
    have h1 := r1 i x hx y hy hxy (he.trans (min_le_left _ _))
    have h2 := r1' i x hx y hy hxy (he.trans (min_le_right _ _))
    have h3 : M' * (K i y - K i x) ≤ ε / 2 := by
      calc M' * (K i y - K i x) ≤ M' * (ε / (2 * (M' + 1))) := by gcongr
        _ ≤ (M' + 1) * (ε / (2 * (M' + 1))) := by gcongr; linarith
        _ = _ := by field_simp
    have h4 : M * (K' i y - K' i x) ≤ ε / 2 := by
      calc M * (K' i y - K' i x) ≤ M * (ε / (2 * (M + 1))) := by gcongr
        _ ≤ (M + 1) * (ε / (2 * (M + 1))) := by gcongr; linarith
        _ = _ := by field_simp
    linarith
  · rw [abs_mul]; exact mul_le_mul (m1 i x hx) (m1' i x hx) (abs_nonneg _) hM

/-- Composition with functions that are Lipschitz on the range. -/
lemma lip (h : Reg e D F) {Φ : ℝ → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hΦ : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, |Φ (F i y) - Φ (F i x)| ≤ C * |F i y - F i x|)
    (hb : ∀ i, ∀ x ∈ D i, |Φ (F i x)| ≤ M) : Reg e D fun i x => Φ (F i x) := by
  obtain ⟨⟨K, k1, k2⟩, -⟩ := h
  refine ⟨⟨fun i x => C * K i x, fun i x hx y hy hxy => ?_, fun ε hε => ?_⟩, M, hM, hb⟩
  · refine (hΦ i x hx y hy).trans ?_
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (k1 i x hx y hy hxy) hC
  · obtain ⟨ρ, hρ, r1⟩ := k2 (ε / (C + 1)) (by positivity)
    refine ⟨ρ, hρ, fun i x hx y hy hxy he => ?_⟩
    have h1 := r1 i x hx y hy hxy he
    calc C * K i y - C * K i x = C * (K i y - K i x) := by ring
      _ ≤ C * (ε / (C + 1)) := by gcongr
      _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := by field_simp

lemma congr (h : Reg e D F) (he : ∀ i, ∀ x ∈ D i, F' i x = F i x) : Reg e D F' := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  exact ⟨⟨K, fun i x hx y hy hxy => by rw [he i x hx, he i y hy]; exact k1 i x hx y hy hxy, k2⟩,
    M, hM, fun i x hx => by rw [he i x hx]; exact m1 i x hx⟩

lemma mono {D' : ι → Set ℝ} (h : Reg e D F) (hD : ∀ i, D' i ⊆ D i) : Reg e D' F := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  exact ⟨⟨K, fun i => (k1 i).mono (hD i), fun ε hε => (k2 ε hε).imp fun ρ hρ => ⟨hρ.1,
    fun i x hx y hy => hρ.2 i x (hD i hx) y (hD i hy)⟩⟩, M, hM, fun i x hx => m1 i x (hD i hx)⟩

lemma neg (h : Reg e D F) : Reg e D fun i x => -F i x := by
  refine ((const (a := fun _ : ι => (-1 : ℝ)) (M := 1) (by simp)).mul h).congr fun i x _ => ?_
  ring

lemma sub (h : Reg e D F) (h' : Reg e D F') : Reg e D fun i x => F i x - F' i x :=
  (h.add h'.neg).congr fun _ _ _ => sub_eq_add_neg _ _

lemma cmul (h : Reg e D F) {a : ι → ℝ} {M : ℝ} (ha : ∀ i, |a i| ≤ M) :
    Reg e D fun i x => a i * F i x := (const ha).mul h

lemma inv (h : Reg e D F) {δ : ℝ} (hδ : 0 < δ) (hF : ∀ i, ∀ x ∈ D i, δ ≤ F i x) :
    Reg e D fun i x => (F i x)⁻¹ := by
  refine h.lip (Φ := fun u => u⁻¹) (C := δ⁻¹ ^ 2) (M := δ⁻¹) (by positivity) (by positivity)
    (fun i x hx y hy => ?_) (fun i x hx => ?_)
  · have h1 := hF i x hx; have h2 := hF i y hy
    have p1 : 0 < F i x := hδ.trans_le h1; have p2 : 0 < F i y := hδ.trans_le h2
    have e1 : (F i y)⁻¹ - (F i x)⁻¹ = -((F i y)⁻¹ * (F i x)⁻¹ * (F i y - F i x)) := by
      field_simp; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos (by positivity), sq]
    gcongr
  · have h1 := hF i x hx; have p1 : 0 < F i x := hδ.trans_le h1
    rw [abs_of_pos (by positivity)]; gcongr

lemma div (h : Reg e D F) (h' : Reg e D F') {δ : ℝ} (hδ : 0 < δ) (hF : ∀ i, ∀ x ∈ D i, δ ≤ F' i x) :
    Reg e D fun i x => F i x / F' i x := h.mul (h'.inv hδ hF)

lemma sqrt (h : Reg e D F) {δ : ℝ} (hδ : 0 < δ) (hF : ∀ i, ∀ x ∈ D i, δ ≤ F i x) :
    Reg e D fun i x => √(F i x) := by
  obtain ⟨M, hM, m1⟩ := h.bdd
  refine h.lip (Φ := Real.sqrt) (C := (√δ)⁻¹) (M := √M) (by positivity) (by positivity)
    (fun i x hx y hy => ?_) (fun i x hx => ?_)
  · have h1 := hF i x hx; have h2 := hF i y hy
    have p : 0 < √δ := Real.sqrt_pos.mpr hδ
    have q1 : √δ ≤ √(F i x) := Real.sqrt_le_sqrt h1
    have q2 : √δ ≤ √(F i y) := Real.sqrt_le_sqrt h2
    have e1 : F i y - F i x = (√(F i y) - √(F i x)) * (√(F i y) + √(F i x)) := by
      have := Real.sq_sqrt (hδ.le.trans h1); have := Real.sq_sqrt (hδ.le.trans h2); nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ p, e1, abs_mul, abs_of_pos (by linarith : 0 < √(F i y) + √(F i x))]
    gcongr; linarith
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (m1 i x hx))

lemma exp (h : Reg e D F) : Reg e D fun i x => Real.exp (F i x) := by
  obtain ⟨M, hM, m1⟩ := h.bdd
  refine h.lip (Φ := Real.exp) (C := Real.exp M) (M := Real.exp M) (by positivity) (by positivity)
    (fun i x hx y hy => ?_) (fun i x hx => ?_)
  · have key : ∀ u v : ℝ, u ≤ v → v ≤ M → Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
      intro u v huv hv
      have h1 := Real.add_one_le_exp (u - v)
      have h2 : Real.exp u = Real.exp v * Real.exp (u - v) := by rw [← Real.exp_add]; ring_nf
      have h3 := Real.exp_le_exp.mpr hv
      have h4 := Real.exp_pos v
      calc Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by rw [h2]; ring
        _ ≤ Real.exp v * (v - u) := mul_le_mul_of_nonneg_left (by linarith) h4.le
        _ ≤ _ := by have : 0 ≤ v - u := by linarith
                    gcongr
    have b1 := (le_abs_self _).trans (m1 i x hx); have b2 := (le_abs_self _).trans (m1 i y hy)
    rcases le_total (F i x) (F i y) with g | g
    · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr g]), abs_of_nonneg (by linarith)]
      exact key _ _ g b2
    · rw [abs_sub_comm, abs_sub_comm (F i y), abs_of_nonneg (by linarith [Real.exp_le_exp.mpr g]),
        abs_of_nonneg (by linarith)]
      exact key _ _ g b1
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (m1 i x hx))

/-- Monotone functions with a uniform modulus of continuity. -/
lemma of_mono (hm : ∀ i, MonotoneOn (F i) (D i) ∨ AntitoneOn (F i) (D i)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ x ∈ D i, |F i x| ≤ M)
    (hc : ∀ ε > 0, ∃ ρ > 0, ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, x ≤ y → e i y - e i x ≤ ρ →
      |F i y - F i x| ≤ ε) : Reg e D F := by
  classical
  refine ⟨⟨fun i x => if MonotoneOn (F i) (D i) then F i x else -F i x, fun i x hx y hy hxy => ?_,
    fun ε hε => ?_⟩, M, hM, hb⟩
  · by_cases h : MonotoneOn (F i) (D i)
    · simp only [h, ite_true]
      rw [abs_of_nonneg (sub_nonneg.mpr (h hx hy hxy))]
    · simp only [h, ite_false]
      have := (hm i).resolve_left h hx hy hxy
      rw [abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨ρ, hρ, h1⟩ := hc ε hε
    refine ⟨ρ, hρ, fun i x hx y hy hxy he => ?_⟩
    have := abs_le.mp (h1 i x hx y hy hxy he)
    by_cases h : MonotoneOn (F i) (D i)
    · simp only [h, ite_true]; linarith
    · simp only [h, ite_false]; linarith

/-- The square root of a nonnegative monotone member. -/
lemma sqrt_mono (h : Reg e D F) (h0 : ∀ i, ∀ x ∈ D i, 0 ≤ F i x)
    (hm : ∀ i, MonotoneOn (F i) (D i) ∨ AntitoneOn (F i) (D i)) :
    Reg e D fun i x => √(F i x) := by
  obtain ⟨⟨K, k1, k2⟩, M, hM, m1⟩ := h
  refine of_mono (fun i => (hm i).imp (fun h x hx y hy hxy => Real.sqrt_le_sqrt (h hx hy hxy))
    fun h x hx y hy hxy => Real.sqrt_le_sqrt (h hx hy hxy)) (Real.sqrt_nonneg M) (fun i x hx => ?_)
    fun ε hε => ?_
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (m1 i x hx))
  · obtain ⟨ρ, hρ, r1⟩ := k2 (ε ^ 2) (by positivity)
    refine ⟨ρ, hρ, fun i x hx y hy hxy he => ?_⟩
    have h1 := (k1 i x hx y hy hxy).trans (r1 i x hx y hy hxy he)
    have key : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v - u ≤ ε ^ 2 → √v - √u ≤ ε := by
      intro u v hu huv hv
      have : √v ≤ √u + ε := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt hu; have := Real.sqrt_nonneg u; nlinarith
      linarith
    have h2 := abs_le.mp h1
    rcases le_total (F i x) (F i y) with g | g
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt g))]
      exact key _ _ (h0 i x hx) g h2.2
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt g))]
      exact key _ _ (h0 i y hy) g (by linarith)

end Reg

/-- A bounded monotone continuous function on an open interval is uniformly continuous. -/
lemma unif_of_mono {G : ℝ → ℝ} {p q M : ℝ} (hpq : p < q) (hc : ContinuousOn G (Ioo p q))
    (hm : MonotoneOn G (Ioo p q) ∨ AntitoneOn G (Ioo p q)) (hb : ∀ x ∈ Ioo p q, |G x| ≤ M) :
    ∀ ε > 0, ∃ ρ > 0, ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, |y - x| ≤ ρ → |G y - G x| ≤ ε := by
  have main : ∀ H : ℝ → ℝ, ContinuousOn H (Ioo p q) → MonotoneOn H (Ioo p q) →
      (∀ x ∈ Ioo p q, |H x| ≤ M) →
      ∀ ε > 0, ∃ ρ > 0, ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, |y - x| ≤ ρ → |H y - H x| ≤ ε := by
    intro H hc hm hb ε hε
    have hne : (Ioo p q).Nonempty := nonempty_Ioo.mpr hpq
    have h1 := hm.tendsto_nhdsWithin_Ioo_left hne ⟨M, by
      rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hb x hx)).2⟩
    have h2 := hm.tendsto_nhdsWithin_Ioo_right hne ⟨-M, by
      rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hb x hx)).1⟩
    have h3 := continuousOn_Icc_extendFrom_Ioo hc h2 h1
    have h4 := isCompact_Icc.uniformContinuousOn_of_continuous h3
    rw [Metric.uniformContinuousOn_iff_le] at h4
    obtain ⟨ρ, hρ, h5⟩ := h4 ε hε
    refine ⟨ρ, hρ, fun x hx y hy hxy => ?_⟩
    have h6 := h5 y (Ioo_subset_Icc_self hy) x (Ioo_subset_Icc_self hx) (by rwa [Real.dist_eq])
    have h7 : ∀ z ∈ Ioo p q, extendFrom (Ioo p q) H z = H z := fun z hz =>
      extendFrom_eq (subset_closure hz) (hc z hz)
    rwa [h7 y hy, h7 x hx, Real.dist_eq] at h6
  rcases hm with hm | hm
  · exact main G hc hm hb
  · intro ε hε
    obtain ⟨ρ, hρ, h1⟩ := main (fun x => -G x) hc.neg hm.neg (fun x hx => by
      rw [abs_neg]; exact hb x hx) ε hε
    refine ⟨ρ, hρ, fun x hx y hy hxy => ?_⟩
    have := h1 x hx y hy hxy
    rwa [show -G y - -G x = -(G y - G x) by ring, abs_neg] at this

/-- The same with the coordinate `1/x`, on `(p, q)` or `(p, ∞)` with `p > 0`. -/
lemma unif_inv {G : ℝ → ℝ} {A : Set ℝ} {p M : ℝ} (hp : 0 < p) (hA : A = Ioi p ∨ ∃ q > p, A = Ioo p q)
    (hc : ContinuousOn G A) (hm : MonotoneOn G A ∨ AntitoneOn G A) (hb : ∀ x ∈ A, |G x| ≤ M) :
    ∀ ε > 0, ∃ ρ > 0, ∀ x ∈ A, ∀ y ∈ A, |1 / y - 1 / x| ≤ ρ → |G y - G x| ≤ ε := by
  obtain ⟨p', q', hpq, hp0, h1, h2⟩ : ∃ p' q' : ℝ, p' < q' ∧ 0 ≤ p' ∧
      (∀ z ∈ Ioo p' q', 1 / z ∈ A) ∧ ∀ x ∈ A, 0 < x ∧ 1 / x ∈ Ioo p' q' := by
    rcases hA with rfl | ⟨q, hq, rfl⟩
    · refine ⟨0, 1 / p, by positivity, le_rfl, fun z hz => ?_, fun x hx => ?_⟩
      · exact (lt_one_div hz.1 hp).mp hz.2
      · have hx' : 0 < x := hp.trans hx
        exact ⟨hx', by positivity, one_div_lt_one_div_of_lt hp hx⟩
    · have hq0 : 0 < q := hp.trans hq
      refine ⟨1 / q, 1 / p, one_div_lt_one_div_of_lt hp hq, by positivity, fun z hz => ?_,
        fun x hx => ?_⟩
      · have hz0 : 0 < z := lt_trans (by positivity) hz.1
        exact ⟨(lt_one_div hz0 hp).mp hz.2, (one_div_lt hq0 hz0).mp hz.1⟩
      · have hx' : 0 < x := hp.trans hx.1
        exact ⟨hx', one_div_lt_one_div_of_lt hx' hx.2, one_div_lt_one_div_of_lt hp hx.1⟩
  have hz0 : ∀ z ∈ Ioo p' q', 0 < z := fun z hz => hp0.trans_lt hz.1
  have hc' : ContinuousOn (fun z => G (1 / z)) (Ioo p' q') :=
    hc.comp (continuousOn_const.div continuousOn_id fun z hz => (hz0 z hz).ne') h1
  have hm' : MonotoneOn (fun z => G (1 / z)) (Ioo p' q') ∨
      AntitoneOn (fun z => G (1 / z)) (Ioo p' q') := by
    rcases hm with hm | hm
    · exact Or.inr fun x hx y hy hxy => hm (h1 y hy) (h1 x hx)
        (one_div_le_one_div_of_le (hz0 x hx) hxy)
    · exact Or.inl fun x hx y hy hxy => hm (h1 y hy) (h1 x hx)
        (one_div_le_one_div_of_le (hz0 x hx) hxy)
  intro ε hε
  obtain ⟨ρ, hρ, h3⟩ := unif_of_mono hpq hc' hm' (fun z hz => hb _ (h1 z hz)) ε hε
  refine ⟨ρ, hρ, fun x hx y hy hxy => ?_⟩
  have := h3 _ (h2 x hx).2 _ (h2 y hy).2 hxy
  simpa using this

/-- The coordinate controls `1/x`. -/
def Ctl (e : ι → ℝ → ℝ) (D : ι → Set ℝ) : Prop :=
  ∃ C > 0, ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, x ≤ y → |1 / y - 1 / x| ≤ C * (e i y - e i x)

lemma Ctl.mono {D' : ι → Set ℝ} (h : Ctl e D) (hD : ∀ i, D' i ⊆ D i) : Ctl e D' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun i x hx y hy => h i x (hD i hx) y (hD i hy)⟩

/-- Functions that do not depend on the parameter. -/
lemma Reg.base (he : Ctl e D) {G : ℝ → ℝ} {A : Set ℝ} {p M : ℝ} (hp : 0 < p)
    (hA : A = Ioi p ∨ ∃ q > p, A = Ioo p q) (hc : ContinuousOn G A)
    (hm : MonotoneOn G A ∨ AntitoneOn G A) (hb : ∀ x ∈ A, |G x| ≤ M) (hD : ∀ i, D i ⊆ A) :
    Reg e D fun _ => G := by
  obtain ⟨C, hC, he⟩ := he
  have hM : ∀ i, ∀ x ∈ D i, |G x| ≤ |M| := fun i x hx => (hb x (hD i hx)).trans (le_abs_self M)
  refine Reg.of_mono (fun i => hm.imp (fun h => h.mono (hD i)) fun h => h.mono (hD i))
    (abs_nonneg M) hM fun ε hε => ?_
  obtain ⟨ρ, hρ, h1⟩ := unif_inv hp hA hc hm hb ε hε
  refine ⟨ρ / C, by positivity, fun i x hx y hy hxy h => h1 x (hD i hx) y (hD i hy) ?_⟩
  refine (he i x hx y hy hxy).trans ?_
  rw [le_div_iff₀ hC] at h; linarith

end Transfer
