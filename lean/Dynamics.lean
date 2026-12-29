import Dynamics.Expansion
import Dynamics.BelowCrisis
import Dynamics.Lifetime
import Dynamics.Attractor
import Dynamics.Horseshoe

/-!
# Section 6 of the paper

* `Dynamics.Slices`, `Right`, `SpeedRight`, `SpeedLeft`, `Coordinates`, `System`, `Expansion`:
  Proposition 9.
* `Dynamics.Transfer`, `Holes`, `Density`, `InverseBranch`, `Survivors`: transfer operators of
  expanding maps with three full branches and a hole (Lemmas 10 and 11 and the abstract parts of
  Theorems 12, 13 and 14). These files do not mention `f_c`.
* `Dynamics.Regular`, `Factors`, `Families`, `WeightRight`, `FineRight`, `FineLeft`, `Uniform`: the
  weights of the branches of `T` satisfy the hypotheses, with constants that are uniform in `c`.
* `Dynamics.Birkhoff`: Birkhoff's ergodic theorem.
* `Dynamics.InvariantMeasure`, `TypicalOrbits`, `Drift`, `Attractor`: Theorem 12.
* `Dynamics.NullSets`, `Orbits`, `BelowCrisis`: Theorem 13.
* `Dynamics.HoleSize`, `Lifetime`: Theorem 14.
* `Dynamics.Horseshoe`: Proposition 15.
-/
