module

public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.Dynamics.TopologicalEntropy.Subset
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two estimates for topological entropy

* `entropy_ge_of_onto`: a horseshoe of `m` pairwise disjoint closed sets, each mapped onto `F` by
  the `N`-th iterate, forces entropy at least `log m / N`.
* `entropy_le_of_pieces`: on an invariant subset of a compact interval, if the `i`-th iterate is
  injective on each of `C * ρ ^ (i / 2)` pieces, the entropy is at most `log ρ / 2`. This is the
  part of the Misiurewicz–Szlenk theorem that the paper uses.

`Dynamics.coverEntropy` is Mathlib's topological entropy (Bowen–Dinaburg).
-/

@[expose] public section

open Set Filter Topology Uniformity UniformSpace Dynamics

namespace Crisis

section lower

variable {E : Type*} [UniformSpace E] [CompactSpace E] {g : E → E} {F : Set E}

omit [UniformSpace E] [CompactSpace E] in
lemma exists_itinerary {ι : Type*} {P : ι → Set E} {N : ℕ} (sub : ∀ i, P i ⊆ F)
    (onto : ∀ i, F ⊆ g^[N] '' P i) (hF : F.Nonempty) :
    ∀ (n : ℕ) (v : Fin n → ι), ∃ x ∈ F, ∀ j : Fin n, g^[N * j] x ∈ P (v j) := by
  intro n
  induction n with
  | zero => intro v; obtain ⟨x, hx⟩ := hF; exact ⟨x, hx, fun j => j.elim0⟩
  | succ n ih =>
    intro v
    obtain ⟨x', hx', h'⟩ := ih (fun j => v j.succ)
    obtain ⟨x, hx, e⟩ := onto (v 0) hx'
    refine ⟨x, sub _ hx, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hx
    · have : N * (j.succ : ℕ) = N * j + N := by simp [Nat.mul_succ]
      rw [this, Function.iterate_add_apply, e]; exact h' j

theorem entropy_ge_of_onto {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → Set E} {N : ℕ}
    (hN : 0 < N) (closed : ∀ i, IsClosed (P i)) (disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (sub : ∀ i, P i ⊆ F) (onto : ∀ i, F ⊆ g^[N] '' P i) (hF : F.Nonempty) :
    ((Real.log (Fintype.card ι) / N : ℝ) : EReal) ≤ coverEntropy g F := by
  classical
  have h1 : ∀ i j, ∃ V ∈ 𝓤 E, i ≠ j →
      ∀ x ∈ P i, ∀ y ∈ P j, ∀ z, (x, z) ∈ V → (y, z) ∈ V → False := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ, univ_mem, fun h => absurd hij h⟩
    · obtain ⟨V, hV, h⟩ := (disj i j hij).exists_uniform_thickening (closed i).isCompact (closed j)
      exact ⟨Prod.swap ⁻¹' V, tendsto_swap_uniformity hV, fun _ x hx y hy z h1 h2 =>
        Set.disjoint_left.mp h (mem_iUnion₂.mpr ⟨x, hx, h1⟩) (mem_iUnion₂.mpr ⟨y, hy, h2⟩)⟩
  choose V hV hdis using h1
  set W := ⋂ i, ⋂ j, V i j with hW
  have hWu : W ∈ 𝓤 E := iInter_mem.mpr fun i => iInter_mem.mpr fun j => hV i j
  have hWV : ∀ i j, W ⊆ V i j := fun i j => (iInter_subset _ i).trans (iInter_subset _ j)
  have key : ∀ n, ((Fintype.card ι ^ n : ℕ) : ℕ∞) ≤ netMaxcard g F W (N * n) := by
    intro n
    choose pt hptF hpt using exists_itinerary (g := g) sub onto hF n
    have mem : ∀ x z, z ∈ (dynEntourage g W (N * n)).inv.ball x ↔
        ∀ k < N * n, (g^[k] x, g^[k] z) ∈ W := fun x z => mem_dynEntourage
    have sep : ∀ v v', v ≠ v' → Disjoint ((dynEntourage g W (N * n)).inv.ball (pt v))
        ((dynEntourage g W (N * n)).inv.ball (pt v')) := by
      intro v v' hv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      rw [Set.disjoint_left]
      intro z hz hz'
      have hlt : N * (j : ℕ) < N * n := Nat.mul_lt_mul_of_pos_left j.2 hN
      exact hdis (v j) (v' j) hj _ (hpt v j) _ (hpt v' j) _ (hWV _ _ ((mem _ _).mp hz _ hlt))
        (hWV _ _ ((mem _ _).mp hz' _ hlt))
    have hrefl : ∀ x, x ∈ (dynEntourage g W (N * n)).inv.ball x :=
      fun x => (mem x x).mpr fun k _ => refl_mem_uniformity hWu
    have hinj : Function.Injective pt := by
      intro v v' e
      by_contra hv
      have := sep v v' hv
      rw [e] at this
      exact Set.disjoint_left.mp this (hrefl _) (hrefl _)
    have net : IsDynNetIn g F W (N * n) ((Finset.univ.image pt : Finset E) : Set E) := by
      constructor
      · intro x hx
        simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx
        obtain ⟨v, rfl⟩ := hx; exact hptF v
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx hy
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨v', rfl⟩ := hy
        exact sep v v' (fun h => hxy (by rw [h]))
    have := net.card_le_netMaxcard
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin] at this
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy g F hWu)
  unfold netEntropyEntourage
  refine Frequently.le_expGrowthSup ?_
  rw [frequently_atTop]
  intro K
  refine ⟨N * K, Nat.le_mul_of_pos_left K hN, ?_⟩
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((Real.log (Fintype.card ι) / N : ℝ) : EReal) * ((N * K : ℕ) : EReal)
      = ((K * Real.log (Fintype.card ι) : ℝ) : EReal) := by
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul]
    congr 1; push_cast; field_simp
  rw [e1, EReal.exp_coe, Real.exp_natCast_mul, Real.exp_log hm]
  calc ENNReal.ofReal ((Fintype.card ι : ℝ) ^ K)
      = (((Fintype.card ι ^ K : ℕ) : ℕ∞) : ENNReal) := by
        rw [ENNReal.ofReal_pow hm.le, ENNReal.ofReal_natCast]; simp
    _ ≤ _ := ENat.toENNReal_mono (key K)

end lower

section upper

variable {E : Type*} [ConditionallyCompleteLinearOrder E] [DenselyOrdered E] [UniformSpace E]
  [OrderTopology E] [CompactSpace E] {g : E → E} {F : Set E}

/-- `k` is injective on each of `M` sets that cover `S`. -/
def InjPieces {A B : Type*} (k : A → B) (S : Set A) (M : ℕ) : Prop :=
  ∃ P : Fin M → Set A, S ⊆ ⋃ j, P j ∧ ∀ j, InjOn k (P j)

lemma InjPieces.comp {A B C : Type*} {k : A → B} {l : B → C} {S : Set A} {S' : Set B} {M M' : ℕ}
    (hk : InjPieces k S M) (hl : InjPieces l S' M') (hm : MapsTo k S S') :
    InjPieces (l ∘ k) S (M * M') := by
  obtain ⟨P, hP, iP⟩ := hk
  obtain ⟨Q, hQ, iQ⟩ := hl
  refine ⟨fun j => P (finProdFinEquiv.symm j).1 ∩ k ⁻¹' Q (finProdFinEquiv.symm j).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hP hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hQ (hm hx))
    exact mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using ⟨hi, hj⟩⟩
  · intro j x hx y hy h
    exact iP _ hx.1 hy.1 (iQ _ hx.2 hy.2 h)

lemma InjPieces.union {A B : Type*} {k : A → B} {S S' : Set A} {M M' : ℕ}
    (h : InjPieces k S M) (h' : InjPieces k S' M') : InjPieces k (S ∪ S') (M + M') := by
  obtain ⟨P, hP, iP⟩ := h
  obtain ⟨Q, hQ, iQ⟩ := h'
  refine ⟨Fin.append P Q, ?_, fun j => ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hP hx)
      exact mem_iUnion.mpr ⟨Fin.castAdd M' i, by rwa [Fin.append_left]⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hQ hx)
      exact mem_iUnion.mpr ⟨Fin.natAdd M i, by rwa [Fin.append_right]⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact iP i
    · rw [Fin.append_right]; exact iQ i

lemma InjPieces.mono {A B : Type*} {k : A → B} {S : Set A} {M M' : ℕ}
    (h : InjPieces k S M) (hM : M ≤ M') : InjPieces k S M' := by
  obtain ⟨P, hP, iP⟩ := h
  have h2 : InjPieces k (∅ : Set A) (M' - M) := ⟨fun _ => ∅, empty_subset _, fun _ => injOn_empty _⟩
  have := InjPieces.union ⟨P, hP, iP⟩ h2
  rwa [union_empty, Nat.add_sub_cancel' hM] at this

lemma InjPieces.preimage_finset {A B : Type*} {k : A → B} {S : Set A} {M : ℕ}
    (h : InjPieces k S M) (D : Finset B) :
    ∃ s : Finset A, (s : Set A) = {x ∈ S | k x ∈ D} ∧ s.card ≤ D.card * M := by
  classical
  obtain ⟨P, hP, iP⟩ := h
  have : ∀ x, ∃ j : Option (Fin M), x ∈ S → ∃ i, j = some i ∧ x ∈ P i := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hP hx); exact ⟨some i, fun _ => ⟨i, rfl, hi⟩⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose J hJ using this
  let T : Finset (B × Option (Fin M)) := D ×ˢ (Finset.univ.image some)
  have maps : MapsTo (fun x => (k x, J x)) {x ∈ S | k x ∈ D} (T : Set _) := by
    intro x hx
    obtain ⟨i, e, -⟩ := hJ x hx.1
    simp only [T, Finset.coe_product, mem_prod, Finset.mem_coe]
    exact ⟨hx.2, by simp [e]⟩
  have inj : InjOn (fun x => (k x, J x)) {x ∈ S | k x ∈ D} := by
    intro x hx y hy e
    obtain ⟨i, e1, h1⟩ := hJ x hx.1
    obtain ⟨i', e2, h2⟩ := hJ y hy.1
    have e3 := congrArg Prod.fst e
    have e4 := congrArg Prod.snd e
    simp only at e3 e4
    rw [e1, e2] at e4
    have := Option.some_injective _ e4
    subst this
    exact iP i h1 h2 e3
  have fin : {x ∈ S | k x ∈ D}.Finite := Set.Finite.of_injOn maps inj T.finite_toSet
  refine ⟨fin.toFinset, by simp, ?_⟩
  have := Finset.card_le_card_of_injOn (s := fin.toFinset) (t := T) (fun x => (k x, J x))
    (by intro x hx; exact maps (by simpa using hx)) (by simpa using inj)
  refine this.trans ?_
  rw [Finset.card_product, Finset.card_image_of_injective _ (Option.some_injective _)]
  simp

omit [DenselyOrdered E] in
/-- Finitely many points cut the compact interval into `U`-small pieces. -/
lemma exists_cuts {U : Set (E × E)} (hU : U ∈ 𝓤 E) :
    ∃ D : Finset E, ∀ x y, x ≤ y → (∀ d ∈ D, d ∉ Icc x y) → (x, y) ∈ U ∧ (y, x) ∈ U := by
  classical
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  have loc : ∀ x : E, ∃ N ∈ 𝓝 x, ∃ D : Finset E, N ⊆ {y | (x, y) ∈ V} ∧
      ∀ p ∈ N, ∀ q, p ≤ q → (∀ d ∈ D, d ∉ Icc p q) → q ∈ N := by
    intro x
    have hS : {y | (x, y) ∈ V} ∈ 𝓝 x := mem_nhds_left x hV
    have hl : ∃ N1 ∈ 𝓝 x, (∀ y ∈ N1, y ≤ x → (x, y) ∈ V) ∧ ∀ p ∈ N1, ∀ q, p ≤ q → q ∈ N1 := by
      by_cases h : ∃ l, l < x
      · obtain ⟨l, hl, hs⟩ := exists_Ioc_subset_of_mem_nhds hS h
        exact ⟨Ioi l, Ioi_mem_nhds hl, fun y hy hyx => hs ⟨hy, hyx⟩,
          fun p hp q hpq => lt_of_lt_of_le hp hpq⟩
      · push Not at h
        exact ⟨univ, univ_mem, fun y _ hyx => by
          rw [le_antisymm hyx (h y)]; exact refl_mem_uniformity hV, fun _ _ _ _ => mem_univ _⟩
    have hr : ∃ N2 ∈ 𝓝 x, ∃ D : Finset E, (∀ y ∈ N2, x ≤ y → (x, y) ∈ V) ∧
        ∀ p ∈ N2, ∀ q, p ≤ q → (∀ d ∈ D, d ∉ Icc p q) → q ∈ N2 := by
      by_cases h : ∃ u, x < u
      · obtain ⟨u, hu, hs⟩ := exists_Ico_subset_of_mem_nhds hS h
        refine ⟨Iio u, Iio_mem_nhds hu, {u}, fun y hy hxy => hs ⟨hxy, hy⟩, fun p hp q _ hd => ?_⟩
        by_contra hq
        exact hd u (by simp) ⟨le_of_lt hp, not_lt.mp hq⟩
      · push Not at h
        exact ⟨univ, univ_mem, ∅, fun y _ hxy => by
          rw [le_antisymm (h y) hxy]; exact refl_mem_uniformity hV, fun _ _ _ _ _ => mem_univ _⟩
    obtain ⟨N1, hN1, a1, b1⟩ := hl
    obtain ⟨N2, hN2, D, a2, b2⟩ := hr
    refine ⟨N1 ∩ N2, inter_mem hN1 hN2, D, fun y hy => ?_, fun p hp q hpq hd =>
      ⟨b1 p hp.1 q hpq, b2 p hp.2 q hpq hd⟩⟩
    rcases le_total y x with h | h
    · exact a1 y hy.1 h
    · exact a2 y hy.2 h
  choose N hN D hsub hup using loc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N (fun x _ => hN x)
  refine ⟨t.biUnion D, fun x y hxy hd => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have hyc := hup c x hxc y hxy fun d hdc => hd d (Finset.mem_biUnion.mpr ⟨c, hc, hdc⟩)
  have h1 : (c, x) ∈ V := hsub c hxc
  have h2 : (c, y) ∈ V := hsub c hyc
  exact ⟨hVU ⟨c, hVs.symm _ _ h1, h2⟩, hVU ⟨c, hVs.symm _ _ h2, h1⟩⟩

theorem cover_bound (hF : MapsTo g F F) (hg : ContinuousOn g F) (D0 : Finset E)
    (hD0F : ∀ d ∈ D0, d ∈ F)
    (hD0 : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → (∀ d ∈ D0, d ∉ Icc x y) → Icc x y ⊆ F)
    {N : ℕ → ℕ} (hN : ∀ i, InjPieces g^[i] F (N i)) {U : Set (E × E)} (hU : U ∈ 𝓤 E) :
    ∃ q : ℕ, ∀ n, coverMincard g F U n ≤ ((2 * (q * ∑ i ∈ Finset.range n, N i) + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨D1, hD1⟩ := exists_cuts hU
  set D := D0 ∪ D1 with hD
  refine ⟨D.card, fun n => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · rw [coverMincard_empty]; simp
  choose s hs hcard using fun i => (hN i).preimage_finset D
  set t := (Finset.range n).biUnion s with ht
  have htcard : t.card ≤ D.card * ∑ i ∈ Finset.range n, N i := by
    rw [Finset.mul_sum]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hcard i)
  have hmem : ∀ x ∈ F, ∀ i < n, g^[i] x ∈ D → x ∈ t := by
    intro x hx i hi h
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    have : x ∈ (s i : Set E) := by rw [hs i]; exact ⟨hx, h⟩
    exact this
  have hiter : ∀ i, MapsTo g^[i] F F := fun i => hF.iterate i
  have hcont : ∀ i, ContinuousOn g^[i] F := by
    intro i
    induction i with
    | zero => exact continuousOn_id
    | succ i ih => rw [Function.iterate_succ]; exact ih.comp hg hF
  have close : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → (∀ d ∈ t, d ∉ Icc x y) → ∀ i < n,
      (g^[i] x, g^[i] y) ∈ U ∧ (g^[i] y, g^[i] x) ∈ U := by
    intro x hx y hy hxy hd i hi
    have hsub : Icc x y ⊆ F := by
      refine hD0 x hx y hy hxy fun d hd0 hdI => hd d ?_ hdI
      exact hmem d (hD0F d hd0) 0 (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ hi))
        (Finset.mem_union_left _ hd0)
    have hpre : IsPreconnected (g^[i] '' Icc x y) :=
      isPreconnected_Icc.image _ ((hcont i).mono hsub)
    have hxI : g^[i] x ∈ g^[i] '' Icc x y := mem_image_of_mem _ (left_mem_Icc.mpr hxy)
    have hyI : g^[i] y ∈ g^[i] '' Icc x y := mem_image_of_mem _ (right_mem_Icc.mpr hxy)
    have avoid : ∀ d ∈ D1, d ∉ g^[i] '' Icc x y := by
      rintro d hdD ⟨z, hz, rfl⟩
      exact hd z (hmem z (hsub hz) i hi (Finset.mem_union_right _ hdD)) hz
    rcases le_total (g^[i] x) (g^[i] y) with h | h
    · exact hD1 _ _ h fun d hdD hdI => avoid d hdD (hpre.Icc_subset hxI hyI hdI)
    · exact (hD1 _ _ h fun d hdD hdI => avoid d hdD (hpre.Icc_subset hyI hxI hdI)).symm
  -- representatives
  let κ : E → ℕ := fun x => (t.filter (· < x)).card
  have hκ : ∀ x ∉ t, ∀ y ∉ t, x ≤ y → κ x = κ y → ∀ d ∈ t, d ∉ Icc x y := by
    intro x hx y hy hxy e d hd hdI
    have h1 : x < d := lt_of_le_of_ne hdI.1 (by rintro rfl; exact hx hd)
    have h2 : d < y := lt_of_le_of_ne hdI.2 (by rintro rfl; exact hy hd)
    have : κ x < κ y := by
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le hxy⟩
      · have := h (Finset.mem_filter.mpr ⟨hd, h2⟩)
        exact absurd (Finset.mem_filter.mp this).2 (not_lt.mpr h1.le)
    omega
  have hrep : ∀ k : ℕ, ∃ y, (∃ x ∈ F, x ∉ t ∧ κ x = k) → y ∈ F ∧ y ∉ t ∧ κ y = k := by
    intro k
    by_cases h : ∃ x ∈ F, x ∉ t ∧ κ x = k
    · obtain ⟨x, h1⟩ := h; exact ⟨x, fun _ => h1⟩
    · exact ⟨x0, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  set T := t ∪ (Finset.range (t.card + 1)).image rep with hT
  have hTcard : T.card ≤ 2 * (D.card * ∑ i ∈ Finset.range n, N i) + 1 := by
    have h1 : T.card ≤ t.card + ((Finset.range (t.card + 1)).image rep).card :=
      Finset.card_union_le _ _
    have h2 : ((Finset.range (t.card + 1)).image rep).card ≤ t.card + 1 := by
      simpa using Finset.card_image_le (s := Finset.range (t.card + 1)) (f := rep)
    omega
  have hcov : IsDynCoverOf g F U n (T : Set E) := by
    intro x hx
    by_cases hxt : x ∈ t
    · refine ⟨x, by simp [hT, hxt], ?_⟩
      exact mem_dynEntourage.mpr fun k _ => refl_mem_uniformity hU
    · have hk : κ x ∈ Finset.range (t.card + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
      obtain ⟨h1, h2, h3⟩ := hrep (κ x) ⟨x, hx, hxt, rfl⟩
      refine ⟨rep (κ x), ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem rep hk))
      · refine mem_dynEntourage.mpr fun k hk => ?_
        rcases le_total x (rep (κ x)) with h | h
        · exact (close x hx _ h1 h (hκ x hxt _ h2 h h3.symm) k hk).1
        · exact (close _ h1 x hx h (hκ _ h2 x hxt h h3) k hk).2
  exact hcov.coverMincard_le_card.trans (by exact_mod_cast hTcard)

theorem entropy_le_of_pieces (hF : MapsTo g F F) (hg : ContinuousOn g F) (D0 : Finset E)
    (hD0F : ∀ d ∈ D0, d ∈ F)
    (hD0 : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → (∀ d ∈ D0, d ∉ Icc x y) → Icc x y ⊆ F)
    {C ρ : ℕ} (hρ : 1 ≤ ρ) (hN : ∀ i, InjPieces g^[i] F (C * ρ ^ (i / 2))) :
    coverEntropy g F ≤ ((Real.log ρ / 2 : ℝ) : EReal) := by
  refine iSup₂_le fun U hU => ?_
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  refine (coverEntropyEntourage_antitone g F hVU).trans ?_
  obtain ⟨q, hq⟩ := cover_bound hF hg D0 hD0F hD0 hN hV
  set M : ℕ := 4 * (q * C) + 1 with hM
  have hMpos : (0 : ℝ) < M := by positivity
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have bound : ∀ j : ℕ, 1 ≤ j →
      coverMincard g F V (2 * j) ≤ ((M * j * ρ ^ j : ℕ) : ℕ∞) := by
    intro j hj
    refine (hq (2 * j)).trans ?_
    have h1 : ∑ i ∈ Finset.range (2 * j), C * ρ ^ (i / 2) ≤ 2 * j * (C * ρ ^ j) := by
      calc ∑ i ∈ Finset.range (2 * j), C * ρ ^ (i / 2)
          ≤ ∑ _i ∈ Finset.range (2 * j), C * ρ ^ j := by
            refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hρ ?_)
            have := Finset.mem_range.mp hi; omega
        _ = 2 * j * (C * ρ ^ j) := by simp
    have h2 : 1 ≤ j * ρ ^ j := Nat.mul_pos hj (Nat.pow_pos hρ)
    have h3 : 2 * (q * ∑ i ∈ Finset.range (2 * j), C * ρ ^ (i / 2)) + 1 ≤ M * j * ρ ^ j := by
      calc 2 * (q * ∑ i ∈ Finset.range (2 * j), C * ρ ^ (i / 2)) + 1
          ≤ 2 * (q * (2 * j * (C * ρ ^ j))) + j * ρ ^ j := by gcongr
        _ = M * j * ρ ^ j := by rw [hM]; ring
    exact_mod_cast h3
  have step : ∀ j : ℕ, 1 ≤ j → coverEntropyEntourage g F (SetRel.comp V V) ≤
      (((Real.log M + Real.log j) / (2 * j) + Real.log ρ / 2 : ℝ) : EReal) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    refine (coverEntropyEntourage_le_log_coverMincard_div hF (n := 2 * j) (by omega)).trans ?_
    have h1 : ENNReal.log (coverMincard g F V (2 * j)) ≤ ((Real.log (M * j * ρ ^ j) : ℝ) : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos (by positivity)]
      refine ENNReal.log_monotone ?_
      refine (ENat.toENNReal_mono (bound j hj)).trans (le_of_eq ?_)
      have : (M * j * ρ ^ j : ℝ) = ((M * j * ρ ^ j : ℕ) : ℝ) := by push_cast; ring
      rw [this, ENNReal.ofReal_natCast]; simp
    refine (EReal.monotone_div_right_of_nonneg (by positivity) h1).trans (le_of_eq ?_)
    beta_reduce
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_div]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hMpos.ne' hj0.ne', Real.log_pow]
    push_cast; field_simp
  have lim : Tendsto (fun j : ℕ => (((Real.log M + Real.log j) / (2 * j) + Real.log ρ / 2 : ℝ) : EReal))
      atTop (𝓝 ((Real.log ρ / 2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h1 : Tendsto (fun j : ℕ => Real.log j / j) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact this.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun j : ℕ => Real.log M / j) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h3 := (((h2.add h1).div_const 2).add_const (Real.log ρ / 2))
    simp only [add_zero, zero_div, zero_add] at h3
    refine h3.congr fun j => ?_
    rcases eq_or_ne (j : ℝ) 0 with h | h
    · rw [h]; simp
    · field_simp
  exact ge_of_tendsto lim (eventually_atTop.mpr ⟨1, step⟩)

end upper

end Crisis
