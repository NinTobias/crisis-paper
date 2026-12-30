# A boundary crisis of c·eˣ·ln|x|

[![Lean](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml/badge.svg)](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml)

The map

$$f_c(x) = c e^x \ln\lvert x\rvert$$

switches abruptly between chaos and a stable fixed point near $c = 0.2073$. The note **[crisis.pdf](paper/crisis.pdf)** explains why, with proofs. All of its theorems are checked in Lean 4.

![Bifurcation diagram of the map: the chaotic band ends where it meets the unstable 2-cycle at c* = 0.2073](paper/crisis_figure.png)

**(a)** Long-term behaviour of the critical orbit. The chaos ends where its edge (blue) meets the unstable 2-cycle (orange). **(b)** The second iterate at the crisis. **(c)** How long the chaos lasts just below the crisis.

> [!NOTE]
> This is a draft without peer review, and no human expert has checked it yet. The proofs, the Lean code and the text were produced by the AI system Claude (Anthropic), see [Background](#background). If you find a mistake or know of earlier work on this map, please open an issue.

## Results

- **Fixed point and 2-cycle.** For $c < c_1 \approx 0.248872$ the map has an attracting fixed point in $(-1,0)$ and exactly one 2-cycle there, which is repelling.
- **The crisis.** The critical orbit lands on this 2-cycle at exactly one parameter, $c^{\ast} = 0.207331423184843\ldots$
- **Above the crisis.** A trapping region that contains the critical orbit stays away from the basin of the fixed point. The distance shrinks to 0 as $c$ decreases to $c^{\ast}$.
- **At the crisis.** There is a chaotic attractor (in the sense of Milnor). It carries an ergodic, absolutely continuous invariant measure with positive Lyapunov exponent, and its topological entropy is $\frac12\ln 3$.
- **Below the crisis.** Almost every orbit converges to the fixed point or tends to $+\infty$. The mean lifetime of the chaotic transients is of exact order $(c^{\ast}-c)^{-1/2}$.

## Lean proofs

A good place to start is [`Challenge.lean`](lean/Challenge.lean). It states the main results in 200 lines that use only Mathlib, without the proofs. [`Solution.lean`](lean/Solution.lean) proves the same statements from the other files, and Lean's tool Comparator checks that the two match and that only the three standard axioms are used.

The table shows where each result of the note is proved. The names link to the files.

| Result in the note | Lean |
|:---|:---|
| Main Theorem | [`main_theorem`](lean/MainTheorem.lean) |
| Theorem 1 (fixed point) | [`existsUnique_fixed`, `IsFixed.hasDerivAt`, `IsFixed.attracting_iff`](lean/Crisis.lean) |
| Lemmas 2 and 3 | [`R_strictMonoOn`, `multiplier_gt_one`](lean/Crisis.lean) |
| Theorem 4 (2-cycle) | [`exists_cycle`, `IsCycle.unique`, `IsCycle.repelling`, `no_cycle`](lean/Crisis.lean) |
| Theorem 4 (derivatives, limits) | [`IsB.hasDerivAt`, `IsB.hasDerivAt_a`, `IsB.continuousOn_deriv`, `tendsto_b_zero`, `tendsto_b_c1`](lean/Crisis.lean) |
| Corollary 5 (basin) | [`tendsto_fixed_all`](lean/Crisis.lean) |
| Theorem 6 (crisis) | [`existsUnique_crisis`, `K_not_tendsto`, `a_lt_beta`, `crit_tendsto`](lean/Crisis.lean), [`Kbar_invariant`, `Kbar_not_invariant`](lean/CrisisAbove.lean) |
| Theorem 6 (above the crisis) | [`trap_apart`, `trap_maps`, `trap_enter`, `trap_dist`](lean/CrisisAbove.lean) |
| After Theorem 6 (critical orbit and 2-cycle) | [`crit_meets_iff`](lean/CrisisAbove.lean) |
| Theorem 7 (entropy) | [`entropy_crisis`, `entropy_below`, `entropy_between`](lean/CrisisEntropy.lean) |
| Proposition 9 (expansion) | [`expansion`](lean/Dynamics/Expansion.lean) |
| Lemma 10 (Lasota–Yorke) | [`lasota_yorke`](lean/Dynamics/Transfer.lean), [`uniform`](lean/Dynamics/Uniform.lean) |
| Lemma 11 (spreading) | [`minor`, `escape_cone`](lean/Dynamics/Holes.lean) |
| Theorem 12 (attractor) | [`attractor`](lean/Dynamics/Attractor.lean), [`milnor`](lean/Dynamics/Milnor.lean) |
| Theorem 13 (below the crisis) | [`below_crisis`, `existsUnique_q`](lean/Dynamics/BelowCrisis.lean) |
| Theorem 14 (lifetimes) | [`lifetime_bounds`](lean/Dynamics/Lifetime.lean) |
| Lemma 15 (smooth factor) | [`reg_omL`, `reg_omR`, `reg_omI`](lean/Dynamics/FineRight.lean) |
| Section 8 (digits) | [`crisis_digits`, `t0_digits`, `c1_digits`, `crit_digits`](lean/CrisisDigits.lean) |

[`Dynamics.lean`](lean/Dynamics.lean) explains how the files behind Section 6 fit together. [`formalization.yaml`](lean/formalization.yaml) records sources, scope and the use of AI in the format of the [Palomar registry](https://palomar-registry.org).

To check the proofs yourself, install [elan](https://github.com/leanprover/elan) and run:

```sh
cd lean
lake exe cache get
lake build
bash check.sh
```

The last command needs Linux with `bubblewrap`. It lists the axioms behind each result and runs Comparator.

## Scripts

```sh
pip install -r requirements.txt
python scripts/certify.py
```

| Script | Purpose |
|:---|:---|
| [`certify.py`](scripts/certify.py) | encloses the constants of the note with interval arithmetic, independently of Lean |
| [`certify_expansion.py`](scripts/certify_expansion.py) | does the same for the inequalities in Appendix A |
| [`lyapunov.py`](scripts/lyapunov.py) | estimates the Lyapunov exponent at the crisis |
| [`make_figure.py`](scripts/make_figure.py) | draws the figures and fits the lifetimes |
| [`generate_digits.py`](scripts/generate_digits.py) | writes the numerical part of `CrisisDigits.lean` |

## Background

I came across this function a few years ago while playing with iterated maps, and it stuck with me. The parameter $c$, the proofs, the Lean code and the text were produced by Claude in a conversation that started from my script.

## License

Code (`scripts/`, `lean/`, `.github/`) is under the [MIT license](LICENSE). The note, its figures and this README are under [CC BY 4.0](LICENSE-CC-BY-4.0).
