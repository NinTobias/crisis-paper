import Dynamics.Uniform
import Dynamics.Survivors
import Dynamics.NullSets

/-!
# Orbits of `f_c` and orbits in the coordinate `y`
-/

open Real Set Transfer MeasureTheory Filter Topology

noncomputable section

namespace Crisis

variable {w t₀ cs cm a b c t s : ℝ}

/-- The second iterate in the coordinate `y`. -/
def Fm (i : Idx w t₀ cs cm) (y : ℝ) : ℝ := eta i.b (Tm i.c (xi i.b y))

lemma measurable_Fm (i : Idx w t₀ cs cm) : Measurable (Fm i) :=
  measurable_eta.comp ((((measurable_f i.c).comp ((measurable_f i.c).comp measurable_neg)).neg).comp
    measurable_xi)

lemma a_lt_beta (i : Idx w t₀ cs cm) : i.a < beta w i.c := by
  obtain ⟨s, Fs, -⟩ := existsUnique_fixed i.sub.hc
  exact (Fs.between i.sub.hc i.sub.H).1.trans
    (fixed_lt_beta i.sub.W i.sub.T0 i.sub.hc i.sub.lt_c1 Fs)

lemma beta_le_tau (i : Idx w t₀ cs cm) (ht : 1 < t) : beta w i.c ≤ tau w i.c t := by
  have h0 := one_lt_winv i.sub.W
  rw [← tau_crit i]
  rcases le_total t (1 / w) with h | h
  · exact (tau_strict' i).antitoneOn ⟨ht, h⟩ (right_mem_Ioc.mpr h0) h
  · exact (tau_strict i).monotoneOn (mem_Ici.mpr le_rfl) h h

lemma f2_xi (i : Idx w t₀ cs cm) (y : ℝ) : f i.c (f i.c (-xi i.b y)) = -Tm i.c (xi i.b y) := by
  unfold Tm; rw [neg_neg]

namespace IsSys

variable {i : Idx w t₀ cs cm} {S : Sys} {t₁ t₂ : ℝ} (R : IsSys i S t₁ t₂)
include R

lemma mem_dom {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (h1 : xi i.b y ≠ 1) :
    y ∈ S.dom ↔ i.b < Tm i.c (xi i.b y) := by
  have hb := i.b_pos
  have hb1 := i.sub.H.b_lt_one
  have W := i.sub.W
  have ht := lt_xi hb hy
  have hey : eta i.b (xi i.b y) = y := eta_xi hb ⟨hy.1.le, hy.2⟩
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact (R.data k).lt y hk
  · intro h
    refine mem_iUnion.mpr ?_
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · refine ⟨0, ?_⟩
      rw [R.p, R.q]
      refine ⟨hy.1, ?_⟩
      have := eta_lt hb ht.le h2
      rwa [hey] at this
    · rw [Tm_gt i h2] at h
      have h3 : xi i.b y ≠ 1 / w := by
        intro e; rw [e, tau_crit] at h; linarith [i.sub.beta_le]
      rcases lt_or_gt_of_ne h3 with h4 | h4
      · have h5 : xi i.b y ∈ OL i := ⟨h2, h4, h⟩
        rw [R.o1] at h5
        refine ⟨1, ?_⟩
        rw [R.p, R.q]
        have a1 := eta_lt hb hb1.le h5.1
        have a2 := eta_lt hb ht.le h5.2
        rw [hey] at a1 a2
        exact ⟨a1, a2⟩
      · have h5 : xi i.b y ∈ OR i := ⟨h4, h⟩
        rw [R.o2] at h5
        refine ⟨2, ?_⟩
        rw [R.p, R.q]
        have h0 := one_lt_winv W
        have a1 := eta_lt hb (by linarith [R.h2] : i.b ≤ t₂) h5
        rw [hey] at a1
        exact ⟨a1, hy.2⟩

lemma F_mem {y : ℝ} (hy : y ∈ S.dom) : Fm i y ∈ Ioo (0 : ℝ) 1 ∧
    -xi i.b (Fm i y) = f i.c (f i.c (-xi i.b y)) := by
  have hb := i.b_pos
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  have h := (R.data k).lt y hk
  refine ⟨eta_memO hb h, ?_⟩
  unfold Fm
  rw [xi_eta hb h.le, f2_xi]

/-- While a point survives, the two orbits agree. -/
lemma orbit : ∀ n, ∀ y ∈ Surv S (Fm i) n, (Fm i)^[n] y ∈ Ioo (0 : ℝ) 1 ∧
    -xi i.b ((Fm i)^[n] y) = (f i.c)^[2 * n] (-xi i.b y)
  | 0, y, hy => ⟨hy, rfl⟩
  | n + 1, y, hy => by
    obtain ⟨h1, h2⟩ := orbit n (Fm i y) hy.2
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, ?_⟩
    rw [Function.iterate_succ_apply, h2, (R.F_mem hy.1).2,
      show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply]
    rfl

omit R in
lemma last {F : ℝ → ℝ} : ∀ n, ∀ y ∈ Surv S F n, y ∉ Surv S F (n + 1) → F^[n] y ∉ S.dom ∨
    F^[n + 1] y ∉ Ioo (0 : ℝ) 1
  | 0, y, _, h => by
    by_contra hcon
    push Not at hcon
    exact h ⟨hcon.1, hcon.2⟩
  | n + 1, y, hy, h => by
    have h1 : F y ∉ Surv S F (n + 1) := fun h' => h ⟨hy.1, h'⟩
    have := last n (F y) hy.2 h1
    rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at this

/-- When a point stops to survive, the orbit of `f` enters `[-b, -β]`. -/
lemma exit {n : ℕ} {y : ℝ} (hy : y ∈ Surv S (Fm i) n) (hy' : y ∉ Surv S (Fm i) (n + 1))
    (h1 : (f i.c)^[2 * n] (-xi i.b y) ≠ -1) :
    (f i.c)^[2 * (n + 1)] (-xi i.b y) ∈ Icc (-i.b) (-beta w i.c) := by
  obtain ⟨m, e⟩ := R.orbit n y hy
  have hnd : (Fm i)^[n] y ∉ S.dom := by
    rcases last n y hy hy' with h | h
    · exact h
    · intro h2
      rw [Function.iterate_succ_apply'] at h
      exact h (R.F_mem h2).1
  set z := (Fm i)^[n] y
  have hz1 : xi i.b z ≠ 1 := fun h => h1 (by rw [← e, h])
  have h2 := (R.mem_dom m hz1).not.mp hnd
  rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply, ← e]
  change f i.c (f i.c (-xi i.b z)) ∈ _
  rw [f2_xi]
  have hgt : 1 < xi i.b z := by
    rcases lt_or_gt_of_ne hz1 with h | h
    · exfalso
      rw [Tm_lt] at h2
      exact h2 (lt_tau_left i ⟨lt_xi i.b_pos m, h⟩)
    · exact h
  constructor
  · linarith [not_lt.mp h2]
  · rw [Tm_gt i hgt]; linarith [beta_le_tau i hgt]

end IsSys

lemma f_left_ge (i : Idx w t₀ cs cm) {x : ℝ} (hx : x < -i.b) : -i.a ≤ f i.c x := by
  have hb := i.b_pos
  have ha := i.sub.H.a_pos
  rcases le_or_gt x (-1) with h | h
  · have : 0 ≤ f i.c x := by
      unfold f
      have h1 : 0 ≤ log |x| := log_nonneg (by rw [abs_of_neg (by linarith)]; linarith)
      have := i.sub.hc
      positivity
    linarith
  · have h1 := r_strictAnti hb (by linarith : i.b < -x) (by linarith)
    have h2 := i.sub.H.eq_a
    have h3 : f i.c x = -(i.c * r (-x)) := by rw [← f_neg, neg_neg]
    rw [h3, ← h2]
    have := i.sub.hc
    have : i.c * r (-x) ≤ i.c * r i.b := by gcongr
    linarith

lemma null_xi (i : Idx w t₀ cs cm) {N : Set ℝ} (hN : volume N = 0) (hs : N ⊆ Ioo 0 1) :
    volume ((fun y => -xi i.b y) '' N) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun y hy => ?_) hN
  exact (hasDerivAt_xi (hs hy)).neg.differentiableAt.differentiableWithinAt

end Crisis
