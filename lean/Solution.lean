module

public import MainTheorem

/-!
# A boundary crisis in the family `c eˣ ln|x|`: the proofs

The definitions and statements are the same as in `Challenge.lean`. The proofs translate them to the
development, which starts in `Crisis.lean`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Dynamics
open scoped ENNReal

noncomputable section

namespace BoundaryCrisis

/-- The family of maps `f_c(x) = c eˣ ln|x|`. Mathlib sets `log 0 = 0`, so here `f c 0 = 0`, and an orbit
that hits the singularity `0` stays there. Only countably many starting points are affected. Such an
orbit counts as one that never meets the 2-cycle and never converges to the fixed point `-s`. The same
is true under the continuous extension `fhat`, where it ends in the cycle `-∞ ↦ 0 ↦ -∞`. -/
def f (c x : ℝ) : ℝ := c * exp x * log |x|

/-- `p` is a critical point of the family: `p ≠ 0`, and the derivative of `f c` at `p` vanishes for
every `c`. By `existsUnique_critical` there is exactly one such point, `p ≈ -1.7632`. -/
def IsCritical (p : ℝ) : Prop := p ≠ 0 ∧ ∀ c, HasDerivAt (f c) 0 p

/-- `{-a, -b}` is a cycle of period two of `f c` with `-1 < -b < -a < 0`. -/
structure IsCycle (c a b : ℝ) : Prop where
  a_pos : 0 < a
  a_lt_b : a < b
  b_lt_one : b < 1
  map_a : f c (-a) = -b
  map_b : f c (-b) = -a

/-- `c` is a crisis parameter: the orbit of the critical point meets the 2-cycle in `(-1, 0)`, after
any number `n` of steps. -/
def IsCrisis (c : ℝ) : Prop :=
  0 < c ∧ ∃ p a b, IsCritical p ∧ IsCycle c a b ∧ ∃ n, (f c)^[n] p = -a ∨ (f c)^[n] p = -b

/-- `K = (-∞, -b] ∪ [-a, 0) ∪ (0, v]`, where `v = f c p` is the critical value. -/
def K (c p a b : ℝ) : Set ℝ := Iic (-b) ∪ Ico (-a) 0 ∪ Ioc 0 (f c p)

/-- The extension of `f c` to `[-∞, ∞]` by `-∞ ↦ 0`, `0 ↦ -∞`, `∞ ↦ ∞`. By `continuous_fhat` it is
continuous. -/
def fhat (c : ℝ) (x : EReal) : EReal :=
  if x = ⊥ then 0 else if x = ⊤ then ⊤ else if x = 0 then ⊥ else ((f c x.toReal : ℝ) : EReal)

/-- The closure `[-∞, -b] ∪ [-a, v]` of `K` in `[-∞, ∞]`, where `v = f c p`. -/
def Kbar (c p a b : ℝ) : Set EReal :=
  Icc ⊥ ((-b : ℝ) : EReal) ∪ Icc ((-a : ℝ) : EReal) ((f c p : ℝ) : EReal)

/-- The trapping region `[-∞, p₂] ∪ [p₃, p₁]`, where `pₙ` is the `n`-th iterate of the critical
point `p`. -/
def Trap (c p : ℝ) : Set EReal :=
  Icc ⊥ (((f c)^[2] p : ℝ) : EReal) ∪ Icc (((f c)^[3] p : ℝ) : EReal) ((f c p : ℝ) : EReal)

/-- The realm of attraction of `A` under `F`: the real points `x` such that all limit points of the
orbit of `x` lie in `A`. -/
def Realm (F : EReal → EReal) (A : Set EReal) : Set ℝ :=
  {x | ∀ y, MapClusterPt y atTop (fun n : ℕ => F^[n] (x : EReal)) → y ∈ A}

/-- `A` is an attractor of `F` in the sense of Milnor (1985), with respect to Lebesgue measure on
`ℝ`: `A` is closed, its realm of attraction has positive measure, and every strictly smaller closed
set has a realm of attraction that is smaller by a set of positive measure. -/
structure IsMilnorAttractor (F : EReal → EReal) (A : Set EReal) : Prop where
  closed : IsClosed A
  pos : 0 < volume (Realm F A)
  minimal : ∀ A' ⊂ A, IsClosed A' → 0 < volume (Realm F A \ Realm F A')

/-- The lifetime of the transient that starts at `x`: the first `n` with `(f c)^[n] x ∈ (-b, -a)`,
and `∞` if there is none. -/
def lifetime (c a b x : ℝ) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ _ : (f c)^[n] x ∈ Ioo (-b) (-a), (n : ℝ≥0∞)

/-! ### Translation to the definitions of the development

The development in `Crisis.lean` and the other files uses the omega constant `w`, for which the
critical point is `-1/w`, and a number `t₀` for which `c₁ = t₀ (1 - t₀) e^{t₀}`. -/

variable {c cs p a b w t₀ : ℝ}

lemma IsCycle.lib (H : IsCycle c a b) : Crisis.IsCycle c a b :=
  ⟨H.a_pos, H.a_lt_b, H.b_lt_one, H.map_a, H.map_b⟩

lemma of_lib (H : Crisis.IsCycle c a b) : IsCycle c a b :=
  ⟨H.a_pos, H.a_lt_b, H.b_lt_one, H.map_a, H.map_b⟩

lemma fhat_eq : fhat c = Crisis.fhat c := rfl

lemma isCritical (W : Crisis.IsOmega w) : IsCritical (-(1 / w)) := by
  have hw : -(1 / w) ≠ 0 := by have := one_div_pos.mpr W.pos; linarith
  refine ⟨hw, fun c => ?_⟩
  have := Crisis.hasDerivAt_f_ne c hw
  have e : log |(-(1 / w))| + 1 / (-(1 / w)) = 0 := by
    rw [abs_neg, abs_of_pos (one_div_pos.mpr W.pos), one_div, log_inv, W.log_eq]
    simp
  rwa [e, mul_zero] at this

lemma critical_eq (W : Crisis.IsOmega w) (hp : IsCritical p) : p = -(1 / w) := by
  obtain ⟨hp0, hp⟩ := hp
  have h1 := (Crisis.hasDerivAt_f_ne 1 hp0).unique (hp 1)
  have h2 : log |p| + 1 / p = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero one_ne_zero (exp_pos p).ne')
  rcases lt_or_gt_of_ne hp0 with h | h
  · -- `u = -1/p` satisfies `u eᵘ = 1`
    have hu : 0 < -(1 / p) := neg_pos.mpr (one_div_neg.mpr h)
    have h3 : -(1 / p) * exp (-(1 / p)) = 1 := by
      rw [show -(1 / p) = log |p| by linarith, exp_log (abs_pos.mpr hp0), abs_of_neg h]
      have : log (-p) = -(1 / p) := by rw [← abs_of_neg h]; linarith
      rw [this]; field_simp
    have h4 := Crisis.exists_omega.unique ⟨hu, h3⟩ W
    rw [← h4]; field_simp
  · -- `log (1/p) = 1/p` is impossible
    have h3 := log_le_sub_one_of_pos (one_div_pos.mpr h)
    rw [one_div, log_inv] at h3
    rw [abs_of_pos h, one_div] at h2
    linarith

lemma second (W : Crisis.IsOmega w) (hc : 0 < c) :
    (f c)^[2] (-(1 / w)) = -Crisis.beta w c := Crisis.f_f_crit W hc

lemma third (W : Crisis.IsOmega w) (hc : 0 < c) :
    (f c)^[3] (-(1 / w)) = -(c * Crisis.r (Crisis.beta w c)) := by
  rw [Function.iterate_succ_apply', second W hc]; exact Crisis.f_neg c _

lemma K_eq (W : Crisis.IsOmega w) : K c (-(1 / w)) a b = Crisis.K w c a b := by
  unfold K Crisis.K; rw [show f c (-(1 / w)) = _ from Crisis.f_crit W c]

lemma Kbar_eq (W : Crisis.IsOmega w) :
    Kbar c (-(1 / w)) a b = Crisis.Kbar w c a b := by
  unfold Kbar Crisis.Kbar Crisis.XX Crisis.YY
  rw [show f c (-(1 / w)) = _ from Crisis.f_crit W c]

lemma Trap_eq (W : Crisis.IsOmega w) (hc : 0 < c) : Trap c (-(1 / w)) = Crisis.Trap w c := by
  unfold Trap Crisis.Trap
  rw [second W hc, third W hc, show f c (-(1 / w)) = _ from Crisis.f_crit W c]

lemma lt_c1 (ht : Crisis.IsT0 t₀) (H : IsCycle c a b) : c < Crisis.c1 t₀ := by
  by_contra h
  exact Crisis.no_cycle ht (not_lt.mp h) ⟨a, b, H.lib⟩

lemma isCrisis (W : Crisis.IsOmega w) (ht : Crisis.IsT0 t₀) (hcs : cs ∈ Ioo 0 (Crisis.c1 t₀))
    (C : Crisis.IsCrisis w cs) : IsCrisis cs := by
  obtain ⟨a, b, H⟩ := Crisis.exists_cycle ht hcs.1 hcs.2
  exact ⟨hcs.1, _, a, b, isCritical W, of_lib H, (Crisis.crit_meets_iff W ht hcs C hcs H).mpr rfl⟩

lemma crisis_iff (W : Crisis.IsOmega w) (ht : Crisis.IsT0 t₀) (hcs : cs ∈ Ioo 0 (Crisis.c1 t₀))
    (C : Crisis.IsCrisis w cs) : IsCrisis c ↔ c = cs := by
  constructor
  · rintro ⟨hc, p, a, b, hp, H, hn⟩
    obtain rfl := critical_eq W hp
    exact (Crisis.crit_meets_iff W ht hcs C ⟨hc, lt_c1 ht H⟩ H.lib).mp hn
  · rintro rfl; exact isCrisis W ht hcs C

lemma IsCrisis.lib (h : IsCrisis cs) : ∃ t₀ w, Crisis.IsT0 t₀ ∧ Crisis.IsOmega w ∧
    cs ∈ Ioo 0 (Crisis.c1 t₀) ∧ Crisis.IsCrisis w cs := by
  obtain ⟨t₀, ht, -⟩ := Crisis.exists_t0
  obtain ⟨w, W, -⟩ := Crisis.exists_omega
  obtain ⟨c, ⟨hc, C⟩, -⟩ := Crisis.existsUnique_crisis W ht
  obtain rfl := (crisis_iff W ht hc C).mp h
  exact ⟨t₀, w, ht, W, hc, C⟩

/-! ### The theorems -/

/-- The family has exactly one critical point, and it does not depend on `c`. -/
theorem existsUnique_critical : ∃! p, IsCritical p := by
  obtain ⟨w, W, -⟩ := Crisis.exists_omega
  exact ⟨_, isCritical W, fun p hp => critical_eq W hp⟩

/-- `fhat c` is a continuous map of `[-∞, ∞]`. -/
theorem continuous_fhat {c : ℝ} (hc : 0 < c) : Continuous (fhat c) := by
  rw [fhat_eq]; exact Crisis.continuous_fhat hc

/-- **Fixed point, 2-cycle and basin.** There is a parameter `c₁ ≈ 0.248872` such that `f c` has a 2-cycle
`{-a, -b}` in `(-1, 0)` exactly for `c < c₁`. The 2-cycle is then unique and repelling. Between its
points lies an attracting fixed point `-s`, and every orbit that starts in `(-b, -a)` converges to
it. -/
theorem cycle_iff : ∃ c₁ : ℝ, 0.248871817846781 < c₁ ∧ c₁ < 0.248871817846782 ∧ ∀ c > 0,
    ((∃ a b, IsCycle c a b) ↔ c < c₁) ∧
    ∀ a b, IsCycle c a b →
      (∀ a' b', IsCycle c a' b' → a' = a ∧ b' = b) ∧
      1 < deriv (f c)^[2] (-b) ∧
      ∃ s ∈ Ioo a b, f c (-s) = -s ∧ |deriv (f c) (-s)| < 1 ∧
        ∀ x ∈ Ioo (-b) (-a), Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) := by
  obtain ⟨t₀, ht, -⟩ := Crisis.exists_t0
  refine ⟨Crisis.c1 t₀, (Crisis.c1_digits ht).1, (Crisis.c1_digits ht).2, fun c hc => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨a, b, H⟩
    by_contra h
    exact Crisis.no_cycle ht (not_lt.mp h) ⟨a, b, H.lib⟩
  · intro h
    obtain ⟨a, b, H⟩ := Crisis.exists_cycle ht hc h
    exact ⟨a, b, of_lib H⟩
  · intro a b H
    have hlt := lt_c1 ht H
    obtain ⟨s, S, -⟩ := Crisis.existsUnique_fixed hc
    refine ⟨fun a' b' H' => H'.lib.unique ht hc H.lib, ?_, s, S.between hc H.lib, S.map,
      (S.attracting_iff ht hc).mpr hlt, fun x hx => Crisis.tendsto_fixed_all ht hc hlt S H.lib hx⟩
    have h := H.lib.repelling ht
    have e : (f c)^[2] = fun x => Crisis.f c (Crisis.f c x) := rfl
    rw [e, h.1.deriv]; exact h.2

/-- **There is exactly one crisis parameter** `c*`. -/
theorem existsUnique_crisis : ∃! c, IsCrisis c := by
  obtain ⟨t₀, ht, -⟩ := Crisis.exists_t0
  obtain ⟨w, W, -⟩ := Crisis.exists_omega
  obtain ⟨cs, ⟨hcs, C⟩, -⟩ := Crisis.existsUnique_crisis W ht
  refine ⟨cs, isCrisis W ht hcs C, fun c hc => ?_⟩
  exact ((crisis_iff W ht hcs C).mp hc)

/-- The first 25 decimal digits of the crisis parameter. -/
theorem crisis_digits {cs : ℝ} (hcs : IsCrisis cs) :
    0.2073314231848433764952324 < cs ∧ cs < 0.2073314231848433764952325 := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  exact Crisis.crisis_digits W ht h C

/-- **Above the crisis.** Let `c > c*` and let `f c` have a 2-cycle `{-a, -b}` in `(-1, 0)`, that is
`c < c₁`. No orbit that starts in `K` converges to a fixed point `-s` in `(-1, 0)`. The trapping region
contains the critical point, is closed, forward invariant and disjoint from `[-b, -a]`, and every orbit
in `K̄` except the 2-cycle itself enters it. -/
theorem above_crisis {cs c p a b : ℝ} (hcs : IsCrisis cs) (hc : cs < c) (hp : IsCritical p)
    (H : IsCycle c a b) :
    (∀ s ∈ Ioo (0 : ℝ) 1, f c (-s) = -s →
      ∀ x ∈ K c p a b, ¬ Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))) ∧
    (p : EReal) ∈ Trap c p ∧ IsClosed (Trap c p) ∧ MapsTo (fhat c) (Trap c p) (Trap c p) ∧
    Disjoint (Trap c p) (Icc ((-b : ℝ) : EReal) ((-a : ℝ) : EReal)) ∧
    ∀ x ∈ Kbar c p a b, x ≠ ((-a : ℝ) : EReal) → x ≠ ((-b : ℝ) : EReal) →
      ∃ n, (fhat c)^[n] x ∈ Trap c p := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain rfl := critical_eq W hp
  have hlt := lt_c1 ht H
  have hc0 := h.1.trans hc
  rw [K_eq W, Trap_eq W hc0, Kbar_eq W, fhat_eq]
  obtain ⟨h1, h2⟩ := Crisis.trap_apart W ht h.1 C hc hlt H.lib
  refine ⟨fun s hs hf x hx => Crisis.K_not_tendsto W ht h.1 C hc.le hlt H.lib ⟨hs.1, hs.2, hf⟩ hx,
    Or.inl ⟨bot_le, EReal.coe_le_coe_iff.mpr ?_⟩, Crisis.isClosed_Trap,
    Crisis.trap_maps W ht h.1 C hc hlt H.lib, ?_,
    fun x hx => Crisis.trap_enter W ht h.1 C hc hlt H.lib hx⟩
  · linarith [Crisis.one_lt_winv W, Crisis.beta_lt_one W hc0 (hlt.trans (Crisis.c1_lt ht))]
  rw [Set.disjoint_left]
  rintro x (hx | hx) hx'
  · have := EReal.coe_le_coe_iff.mp (hx'.1.trans hx.2); linarith
  · have := EReal.coe_le_coe_iff.mp (hx.1.trans hx'.2); linarith

/-- As `c ↓ c*`, the trapping region comes arbitrarily close to the two ends of the basin `(-b, -a)`: its
end points `p₂ < -b` and `p₃ > -a` have distances to `-b` and `-a` that tend to `0`. -/
theorem distance_tendsto_zero {cs p : ℝ} (hcs : IsCrisis cs) (hp : IsCritical p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ c ∈ Ioo cs (cs + δ), ∃ a b, IsCycle c a b ∧
      (f c)^[2] p ∈ Ioo (-b - ε) (-b) ∧ (f c)^[3] p ∈ Ioo (-a) (-a + ε) := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain rfl := critical_eq W hp
  obtain ⟨B, hB⟩ : ∃ B, Crisis.IsB t₀ B := by
    have : ∀ c, ∃ b, c ∈ Ioo 0 (Crisis.c1 t₀) → ∃ a, Crisis.IsCycle c a b := fun c => by
      by_cases hc : c ∈ Ioo 0 (Crisis.c1 t₀)
      · obtain ⟨a, b, H⟩ := Crisis.exists_cycle ht hc.1 hc.2
        exact ⟨b, fun _ => ⟨a, H⟩⟩
      · exact ⟨0, fun h => absurd h hc⟩
    choose B hB using this
    exact ⟨B, fun c hc => hB c hc⟩
  obtain ⟨d1, d2⟩ := Crisis.trap_dist W ht h C hB
  have e := (d1.eventually (gt_mem_nhds hε)).and ((d2.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT h.2))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp e
  refine ⟨u - cs, sub_pos.mpr hu, fun c hc => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hsub ⟨hc.1, by linarith [hc.2]⟩
  have hc0 := h.1.trans e3.1
  obtain ⟨a, H⟩ := hB c ⟨hc0, e3.2⟩
  obtain ⟨h1, h2⟩ := Crisis.trap_apart W ht h.1 C e3.1 e3.2 H
  have ha := H.eq_a
  refine ⟨a, B c, of_lib H, ?_, ?_⟩
  · rw [second W hc0]; constructor <;> linarith
  · rw [third W hc0]; constructor <;> linarith

/-- **At the crisis**, `K` carries exactly one absolutely continuous invariant probability measure `ν`. It is
ergodic, and Lebesgue almost every point of `K` has the same Lyapunov exponent `lam > 0`. The closure
`K̄ = K ∪ {-∞, 0}` is an attractor of the extended map in the sense of Milnor. -/
theorem at_crisis {cs p a b : ℝ} (hcs : IsCrisis cs) (hp : IsCritical p) (H : IsCycle cs a b) :
    (∃ ν : Measure ℝ, (IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (K cs p a b)ᶜ = 0 ∧
        Ergodic (f cs) ν) ∧
      ∀ m : Measure ℝ, IsProbabilityMeasure m → m ≪ volume → m (K cs p a b)ᶜ = 0 →
        MeasurePreserving (f cs) m m → m = ν) ∧
    (∃ lam : ℝ, 0 < lam ∧ ∀ᵐ x : ℝ, x ∈ K cs p a b →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log |deriv ((f cs)^[n]) x|) atTop (𝓝 lam)) ∧
    IsMilnorAttractor (fhat cs) (Kbar cs p a b) := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain rfl := critical_eq W hp
  rw [K_eq W, Kbar_eq W, fhat_eq]
  obtain ⟨ν, h1, h2, h3, h4, -, h5, -, -, h6⟩ := Crisis.attractor W ht h C H.lib
  obtain ⟨m1, m2, m3⟩ := (Crisis.milnor W ht h C H.lib).2
  exact ⟨⟨ν, ⟨h1, h2, h3, h4⟩, h5⟩, h6, ⟨m1, m2, m3⟩⟩

/-- **At the crisis** the extended map has topological entropy `(log 3) / 2` on `K̄`. The entropy is
Mathlib's `Dynamics.coverEntropy`, defined by covers as in Bowen and Dinaburg. It needs a uniform
structure, and we take the only one that the compact Hausdorff space `[-∞, ∞]` has. -/
theorem entropy_at_crisis {cs p a b : ℝ} (hcs : IsCrisis cs) (hp : IsCritical p)
    (H : IsCycle cs a b) :
    letI : UniformSpace EReal := uniformSpaceOfCompactR1
    coverEntropy (fhat cs) (Kbar cs p a b) = ((log 3 / 2 : ℝ) : EReal) := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain rfl := critical_eq W hp
  rw [Kbar_eq W, fhat_eq]
  exact Crisis.entropy_crisis W ht h.1 C H.lib

/-- **Below the crisis**, Lebesgue almost every orbit converges to the attracting fixed point `-s` or tends
to `∞`. -/
theorem below_crisis {cs c s : ℝ} (hcs : IsCrisis cs) (hc : c ∈ Ioo 0 cs) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hf : f c (-s) = -s) :
    ∀ᵐ x : ℝ, Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) ∨
      Tendsto (fun n => (f c)^[n] x) atTop atTop := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain ⟨q, ⟨hq, hfq⟩, -⟩ := Crisis.existsUnique_q hc.1
  obtain ⟨h1, h2⟩ := Crisis.below_crisis W ht h C hc.1 hc.2 ⟨hs.1, hs.2, hf⟩ hq hfq
  have h3 : ∀ᵐ x : ℝ, x ≠ q := by rw [ae_iff]; simp
  filter_upwards [h1, h3] with x hx hxq
  rcases lt_or_gt_of_ne hxq with h | h
  · exact Or.inl (hx h)
  · exact Or.inr (h2 x h)

/-- **Lifetimes just below the crisis.** Let `{-as, -bs}` be the 2-cycle at `c*`, and let `[-m₂, -m₁]` be a
compact interval to the left of `-bs`. For a starting point that is uniformly distributed in this
interval, the mean lifetime of the transient is of exact order `(c* - c)^(-1/2)` as `c ↑ c*`. -/
theorem mean_lifetime {cs as bs m₁ m₂ : ℝ} (hcs : IsCrisis cs) (H : IsCycle cs as bs)
    (h₁ : bs < m₁) (h₂ : m₁ < m₂) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < δ ∧ ∀ c a b, cs - δ < c → c < cs → IsCycle c a b →
      ENNReal.ofReal (C₁ / √(cs - c)) ≤
        (∫⁻ x in Icc (-m₂) (-m₁), lifetime c a b x) / ENNReal.ofReal (m₂ - m₁) ∧
      (∫⁻ x in Icc (-m₂) (-m₁), lifetime c a b x) / ENNReal.ofReal (m₂ - m₁) ≤
        ENNReal.ofReal (C₂ / √(cs - c)) := by
  obtain ⟨t₀, w, ht, W, h, C⟩ := hcs.lib
  obtain ⟨C₁, C₂, δ, h1, h2, h3, h4⟩ := Crisis.lifetime_bounds W ht h C H.lib h₁ h₂
  exact ⟨C₁, C₂, δ, h1, h2, h3, fun c a b hc hc' H' => h4 c a b hc hc' H'.lib⟩

end BoundaryCrisis
