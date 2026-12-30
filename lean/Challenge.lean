module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# A boundary crisis in the family `c eˣ ln|x|`: the statements

This file contains only definitions and statements, so that the results can be read and checked
without the proofs. Each `sorry` stands for a proof that is given in `Solution.lean`. The results are
those of the note `paper/crisis.pdf` in this repository.

For small `c` the map `f_c(x) = c eˣ ln|x|` has an attracting fixed point `-s` in `(-1, 0)`. Its immediate
basin `(-b, -a)` is bounded by a repelling 2-cycle `{-a, -b}` (`cycle_iff`). There is exactly one
parameter `c* = 0.20733142318484337649...` at which the orbit of the critical point meets this 2-cycle
(`existsUnique_crisis`, `crisis_digits`). There a *boundary crisis* in the sense of Grebogi, Ott and
Yorke takes place:

* for `c > c*` a trapping region stays away from the basin (`above_crisis`), and its distance from the
  basin tends to `0` as `c ↓ c*` (`distance_tendsto_zero`);
* at `c = c*` there is a chaotic attractor (`at_crisis`) with topological entropy `(log 3) / 2`
  (`entropy_at_crisis`);
* for `c < c*` almost every orbit converges to `-s` or to `∞` (`below_crisis`), and the mean lifetime of
  the chaotic transients is of exact order `(c* - c)^(-1/2)` (`mean_lifetime`).

`log` is the natural logarithm, and "almost every" refers to Lebesgue measure.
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

/-- The family has exactly one critical point, and it does not depend on `c`. -/
theorem existsUnique_critical : ∃! p, IsCritical p := by
  sorry

/-- `fhat c` is a continuous map of `[-∞, ∞]`. -/
theorem continuous_fhat {c : ℝ} (hc : 0 < c) : Continuous (fhat c) := by
  sorry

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
  sorry

/-- **There is exactly one crisis parameter** `c*`. -/
theorem existsUnique_crisis : ∃! c, IsCrisis c := by
  sorry

/-- The first 25 decimal digits of the crisis parameter. -/
theorem crisis_digits {cs : ℝ} (hcs : IsCrisis cs) :
    0.2073314231848433764952324 < cs ∧ cs < 0.2073314231848433764952325 := by
  sorry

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
  sorry

/-- As `c ↓ c*`, the trapping region comes arbitrarily close to the two ends of the basin `(-b, -a)`: its
end points `p₂ < -b` and `p₃ > -a` have distances to `-b` and `-a` that tend to `0`. -/
theorem distance_tendsto_zero {cs p : ℝ} (hcs : IsCrisis cs) (hp : IsCritical p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ c ∈ Ioo cs (cs + δ), ∃ a b, IsCycle c a b ∧
      (f c)^[2] p ∈ Ioo (-b - ε) (-b) ∧ (f c)^[3] p ∈ Ioo (-a) (-a + ε) := by
  sorry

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
  sorry

/-- **At the crisis** the extended map has topological entropy `(log 3) / 2` on `K̄`. The entropy is
Mathlib's `Dynamics.coverEntropy`, defined by covers as in Bowen and Dinaburg. It needs a uniform
structure, and we take the only one that the compact Hausdorff space `[-∞, ∞]` has. -/
theorem entropy_at_crisis {cs p a b : ℝ} (hcs : IsCrisis cs) (hp : IsCritical p)
    (H : IsCycle cs a b) :
    letI : UniformSpace EReal := uniformSpaceOfCompactR1
    coverEntropy (fhat cs) (Kbar cs p a b) = ((log 3 / 2 : ℝ) : EReal) := by
  sorry

/-- **Below the crisis**, Lebesgue almost every orbit converges to the attracting fixed point `-s` or tends
to `∞`. -/
theorem below_crisis {cs c s : ℝ} (hcs : IsCrisis cs) (hc : c ∈ Ioo 0 cs) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hf : f c (-s) = -s) :
    ∀ᵐ x : ℝ, Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) ∨
      Tendsto (fun n => (f c)^[n] x) atTop atTop := by
  sorry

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
  sorry

end BoundaryCrisis
