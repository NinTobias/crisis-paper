module

public import Dynamics

/-!
# The main theorem of the introduction

It collects Theorems 1, 4, 6, 12, 13, 14 and Corollary 5. A good place to start reading.

* `f c x = c eˣ ln|x|`, and `fhat c` is its continuous extension to `[-∞, ∞]`.
* `IsFixed c s`: `-s` is a fixed point in `(-1, 0)`. `IsCycle c a b`: `{-a, -b}` is a 2-cycle there.
* `IsCrisis w c`: the critical orbit lands on the 2-cycle after two steps.
* `K` and `Kbar` are the chaotic region and its closure, `Trap` is the set `K'` of Theorem 6.
* `hit c a b x` is the first time at which the orbit of `x` enters `(-b, -a)`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology

noncomputable section

namespace Crisis

/-- **Main Theorem.** -/
theorem main_theorem : ∃ t₀ w cs : ℝ, IsT0 t₀ ∧ IsOmega w ∧ cs ∈ Ioo 0 (c1 t₀) ∧ IsCrisis w cs ∧
    -- the critical orbit meets the 2-cycle, at whatever time, only for `c = c*`
    (∀ c ∈ Ioo 0 (c1 t₀), ∀ a b, IsCycle c a b →
      ((∃ n, (f c)^[n] (-(1 / w)) = -a ∨ (f c)^[n] (-(1 / w)) = -b) ↔ c = cs)) ∧
    -- fixed point, 2-cycle and basin
    (∀ c ∈ Ioo 0 (c1 t₀), ∃ s a b, IsFixed c s ∧ IsCycle c a b ∧ s ∈ Ioo a b ∧
      |deriv (f c) (-s)| < 1 ∧ 1 < deriv (fun x => f c (f c x)) (-b) ∧
      ∀ x ∈ Ioo (-b) (-a), Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))) ∧
    -- (1) above `c*`
    (∀ c ∈ Ioo cs (c1 t₀), ∀ s a b, IsFixed c s → IsCycle c a b →
      (∀ x ∈ K w c a b, ¬ Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))) ∧
      IsClosed (Trap w c) ∧ MapsTo (fhat c) (Trap w c) (Trap w c) ∧
      (∀ x ∈ Kbar w c a b, x ≠ ((-a : ℝ) : EReal) → x ≠ ((-b : ℝ) : EReal) →
        ∃ n, (fhat c)^[n] x ∈ Trap w c) ∧
      b < beta w c ∧ c * r (beta w c) < a) ∧
    (∀ B, IsB t₀ B → Tendsto (fun c => beta w c - B c) (𝓝[>] cs) (𝓝 0) ∧
      Tendsto (fun c => c * r (B c) - c * r (beta w c)) (𝓝[>] cs) (𝓝 0)) ∧
    -- (2) at `c*`
    (∀ a b, IsCycle cs a b →
      (∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (K w cs a b)ᶜ = 0 ∧
        MeasurePreserving (f cs) ν ν) ∧
      (∃ lam : ℝ, 0 < lam ∧ ∀ᵐ x : ℝ, x ∈ K w cs a b →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log |deriv ((f cs)^[n]) x|) atTop (𝓝 lam)) ∧
      IsMilnorAttractor (fhat cs) (Kbar w cs a b)) ∧
    -- (3) below `c*`
    (∀ c ∈ Ioo 0 cs, ∀ s, IsFixed c s → ∀ᵐ x : ℝ,
      Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) ∨ Tendsto (fun n => (f c)^[n] x) atTop atTop) ∧
    -- (4) lifetime
    (∀ as bs m₁ m₂, IsCycle cs as bs → bs < m₁ → m₁ < m₂ →
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < δ ∧ ∀ c a b, cs - δ < c → c < cs → IsCycle c a b →
        ENNReal.ofReal (C₁ / √(cs - c)) ≤
          (∫⁻ x in Icc (-m₂) (-m₁), hit c a b x) / ENNReal.ofReal (m₂ - m₁) ∧
        (∫⁻ x in Icc (-m₂) (-m₁), hit c a b x) / ENNReal.ofReal (m₂ - m₁) ≤
          ENNReal.ofReal (C₂ / √(cs - c))) := by
  obtain ⟨t₀, ht, -⟩ := exists_t0
  obtain ⟨w, W, -⟩ := exists_omega
  obtain ⟨cs, ⟨hcs, C⟩, -⟩ := existsUnique_crisis W ht
  refine ⟨t₀, w, cs, ht, W, hcs, C, fun c hc a b H => crit_meets_iff W ht hcs C hc H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, S, -⟩ := existsUnique_fixed hc.1
    obtain ⟨a, b, H⟩ := exists_cycle ht hc.1 hc.2
    refine ⟨s, a, b, S, H, S.between hc.1 H, (S.attracting_iff ht hc.1).mpr hc.2,
      by rw [(H.repelling ht).1.deriv]; exact (H.repelling ht).2,
      fun x hx => tendsto_fixed_all ht hc.1 hc.2 S H hx⟩
  · intro c hc s a b S H
    obtain ⟨h1, h2⟩ := trap_apart W ht hcs.1 C hc.1 hc.2 H
    exact ⟨fun x hx => K_not_tendsto W ht hcs.1 C hc.1.le hc.2 H S hx, isClosed_Trap,
      trap_maps W ht hcs.1 C hc.1 hc.2 H, fun x hx => trap_enter W ht hcs.1 C hc.1 hc.2 H hx, h1, h2⟩
  · exact fun B hB => trap_dist W ht hcs C hB
  · intro a b H
    obtain ⟨ν, h1, h2, h3, h4, -, h5, -, -, h6⟩ := attractor W ht hcs C H
    exact ⟨⟨ν, ⟨h1, h2, h3, h4.toMeasurePreserving⟩, fun m hm => h5 m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2⟩,
      h6, (milnor W ht hcs C H).2⟩
  · intro c hc s S
    obtain ⟨q, ⟨hq, hfq⟩, -⟩ := existsUnique_q hc.1
    obtain ⟨h1, h2⟩ := below_crisis W ht hcs C hc.1 hc.2 S hq hfq
    have h3 : ∀ᵐ x : ℝ, x ≠ q := by
      rw [ae_iff]; simp
    filter_upwards [h1, h3] with x hx hxq
    rcases lt_or_gt_of_ne hxq with h | h
    · exact Or.inl (hx h)
    · exact Or.inr (h2 x h)
  · exact fun as bs m₁ m₂ Hs h1 h2 => lifetime_bounds W ht hcs C Hs h1 h2

end Crisis
