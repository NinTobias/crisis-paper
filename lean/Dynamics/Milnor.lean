module

public import Dynamics.Attractor
public import CrisisAbove

/-!
# `K̄` is an attractor in the sense of Milnor

Milnor calls a closed set `A` an attractor of `F` if the set of points whose limit points all lie in
`A` has positive measure, and no strictly smaller closed set has the same such set up to measure
zero. Here `F = fhat c*` acts on `[-∞, ∞]` and sizes are measured by Lebesgue measure on `ℝ`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology

noncomputable section

namespace Crisis

variable {w t₀ cs a b : ℝ}

/-- Real points whose `F`-orbit has all its limit points in `A` (the realm of attraction of `A`). -/
def Realm (F : EReal → EReal) (A : Set EReal) : Set ℝ :=
  {x | ∀ p, MapClusterPt p atTop (fun n : ℕ => F^[n] (x : EReal)) → p ∈ A}

/-- Attractors in the sense of Milnor. -/
structure IsMilnorAttractor (F : EReal → EReal) (A : Set EReal) : Prop where
  closed : IsClosed A
  pos : 0 < volume (Realm F A)
  minimal : ∀ A' ⊂ A, IsClosed A' → 0 < volume (Realm F A \ Realm F A')

lemma isClosed_Kbar : IsClosed (Kbar w cs a b) := isClosed_Icc.union isClosed_Icc

lemma coe_mem_Kbar {x : ℝ} (hx : x ∈ K w cs a b) (ha : 0 < a) (hv : 0 < kap w * cs) :
    (x : EReal) ∈ Kbar w cs a b := by
  rcases hx with (h | h) | h
  · exact Or.inl ⟨bot_le, EReal.coe_le_coe_iff.mpr h⟩
  · exact Or.inr ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr (by linarith [h.2])⟩
  · exact Or.inr ⟨EReal.coe_le_coe_iff.mpr (by linarith [h.1]), EReal.coe_le_coe_iff.mpr h.2⟩

/-- `K` is dense in `K̄`. -/
lemma exists_mem_K {p : EReal} (hp : p ∈ Kbar w cs a b) (hv : 0 < kap w * cs)
    {V : Set EReal} (hV : IsOpen V) (hpV : p ∈ V) : ∃ x ∈ K w cs a b, (x : EReal) ∈ V := by
  rcases hp with hp | hp
  · induction p with
    | top => exact absurd hp.2 (not_le.mpr (EReal.coe_lt_top _))
    | coe x => exact ⟨x, Or.inl (Or.inl (EReal.coe_le_coe_iff.mp hp.2)), hpV⟩
    | bot =>
      obtain ⟨M, hM⟩ := (EReal.nhds_bot_basis.mem_iff).mp (hV.mem_nhds hpV)
      refine ⟨min (M - 1) (-b), Or.inl (Or.inl (mem_Iic.mpr (min_le_right _ _))), hM.2 ?_⟩
      exact EReal.coe_lt_coe_iff.mpr (by linarith [min_le_left (M - 1) (-b)])
  · obtain ⟨x, rfl, h1, h2⟩ := real_of_mem hp
    rcases lt_trichotomy x 0 with h | h | h
    · exact ⟨x, Or.inl (Or.inr ⟨h1, h⟩), hpV⟩
    · subst h
      have hc : ContinuousAt (fun y : ℝ => (y : EReal)) 0 := continuous_coe_real_ereal.continuousAt
      have h3 := (hc.preimage_mem_nhds (hV.mem_nhds hpV))
      have h4 : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (y : EReal) ∈ V := nhdsWithin_le_nhds h3
      obtain ⟨y, hy, hy'⟩ := (h4.and (Ioc_mem_nhdsGT hv)).exists
      exact ⟨y, Or.inr hy', hy⟩
    · exact ⟨x, Or.inr ⟨h, h2⟩, hpV⟩

/-- As long as an orbit avoids the singularity, `fhat c` and `f c` have the same orbit. -/
lemma fhat_iterate {x : ℝ} (h : ∀ n, (f cs)^[n] x ≠ 0) (n : ℕ) :
    (fhat cs)^[n] (x : EReal) = (((f cs)^[n] x : ℝ) : EReal) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fhat_coe (h n), Function.iterate_succ_apply']

/-- **Theorem 12 (3)**: at the crisis `K̄` is an attractor in the sense of Milnor. In fact the limit
points of almost every orbit in `K` are exactly the points of `K̄`. -/
theorem milnor (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    (H : IsCycle cs a b) :
    (∀ᵐ x : ℝ, x ∈ K w cs a b → ∀ p,
      MapClusterPt p atTop (fun n : ℕ => (fhat cs)^[n] (x : EReal)) ↔ p ∈ Kbar w cs a b) ∧
    IsMilnorAttractor (fhat cs) (Kbar w cs a b) := by
  have hv : 0 < kap w * cs := mul_pos (kap_pos W) hcs.1
  have hinv := Kbar_invariant W T0 hcs.1 C le_rfl hcs.2 H
  -- limit points stay in the closed invariant set `K̄`
  have sub : ∀ x ∈ K w cs a b, ∀ p,
      MapClusterPt p atTop (fun n : ℕ => (fhat cs)^[n] (x : EReal)) → p ∈ Kbar w cs a b := by
    intro x hx p hp
    have h1 : ∀ n : ℕ, (fhat cs)^[n] (x : EReal) ∈ Kbar w cs a b := fun n =>
      hinv.iterate n (coe_mem_Kbar hx H.a_pos hv)
    by_contra hcon
    obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hp _
      (isClosed_Kbar.isOpen_compl.mem_nhds hcon)).exists
    exact hn (h1 n)
  have ae : ∀ᵐ x : ℝ, x ∈ K w cs a b → ∀ p,
      MapClusterPt p atTop (fun n : ℕ => (fhat cs)^[n] (x : EReal)) ↔ p ∈ Kbar w cs a b := by
    obtain ⟨ν, -, -, -, -, -, -, -, hd, -⟩ := attractor W T0 hcs C H
    have h0 : ∀ᵐ x : ℝ, ∀ n, (f cs)^[n] x ≠ 0 := by
      refine ae_all_iff.mpr fun n => ?_
      rw [ae_iff]
      simp only [not_not]
      exact preimage_iterate_null W hcs.1 (measure_singleton 0) n
    filter_upwards [hd, h0] with x h1 h2 hx p
    refine ⟨sub x hx p, fun hp => ?_⟩
    rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨V', hV', ho, hpV⟩ := mem_nhds_iff.mp hV
    obtain ⟨y, hy, hyV⟩ := exists_mem_K hp hv ho hpV
    refine (h1 hx _ (ho.preimage continuous_coe_real_ereal) ⟨y, hyV, hy⟩).mono fun n hn => ?_
    rw [fhat_iterate h2 n]
    exact hV' hn
  refine ⟨ae, isClosed_Kbar, ?_, fun A' hA' hc => ?_⟩
  · refine lt_of_lt_of_le ?_ (measure_mono fun x hx => sub x hx)
    refine lt_of_lt_of_le ?_ (measure_mono fun x (hx : x ∈ Ioc 0 (kap w * cs)) => Or.inr hx)
    rw [Real.volume_Ioc]; simpa using hv
  · obtain ⟨p, hp, hpA⟩ := exists_of_ssubset hA'
    have h1 : Ioc 0 (kap w * cs) ≤ᵐ[volume]
        (Realm (fhat cs) (Kbar w cs a b) \ Realm (fhat cs) A' : Set ℝ) := by
      filter_upwards [ae] with x h2 hx
      have hx' : x ∈ K w cs a b := Or.inr hx
      exact ⟨sub x hx', fun h3 => hpA (h3 p ((h2 hx' p).mpr hp))⟩
    refine lt_of_lt_of_le ?_ (measure_mono_ae h1)
    rw [Real.volume_Ioc]; simpa using hv

end Crisis
