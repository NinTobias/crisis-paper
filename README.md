# A boundary crisis of c·eˣ·ln|x|

[![Lean](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml/badge.svg)](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml)

The map

$$f_c(x) = c e^x \ln\lvert x\rvert$$

switches abruptly between chaos and a stable fixed point near $c = 0.2073$. This repository contains a [short note](paper/crisis.pdf) that explains why, with proofs, and the code to check it.

![Bifurcation diagram of the map: the chaotic band ends where it meets the unstable 2-cycle at c* = 0.2073](paper/crisis_figure.png)

*(a) Long-term behaviour of the critical orbit. The chaos ends where its edge (blue) meets the unstable 2-cycle (orange). (b) The second iterate at `c*`. (c) How long the chaos lasts just below `c*`.*

**Status:** draft, not peer reviewed. The proofs were produced with the AI system Claude (Anthropic). All theorems of the note and the digits of $c^{\ast}$ are checked by Lean 4. The numerical observations in Section 7 are not proved. No human expert has reviewed the note yet. Corrections are welcome: please open an issue.

## Main results

- **Fixed point.** The fixed point in $(-1,0)$ is attracting exactly for $c < c_1 = t_0(1-t_0)e^{t_0} \approx 0.248872$, where $(1-t_0)\ln(1/t_0) = 1$.
- **2-cycle.** For each such $c$ there is exactly one 2-cycle in $(-1,0)$. It is always repelling.
- **Crisis.** The critical orbit lands on this 2-cycle at exactly one parameter, $c^{\ast} = 0.207331423184843\ldots$
- **Entropy.** At $c^{\ast}$ the map, extended to a compact interval, has topological entropy $\frac12\ln 3$ on an explicit invariant set.
- **Attractor.** At $c^{\ast}$ this set is a chaotic attractor: it carries an ergodic, absolutely continuous invariant measure with positive Lyapunov exponent.
- **Below the crisis.** For $c < c^{\ast}$ almost every orbit converges to the fixed point or tends to $+\infty$. The mean lifetime of the chaotic transients is of exact order $(c^{\ast}-c)^{-1/2}$.

We are not aware of earlier work on this family. If you know of any, please open an issue.

## Background

I came across this function a few years ago while playing with iterated maps, and it stuck with me. The parameter $c$, the proofs, the Lean code and the text were produced by Claude (Anthropic) in a conversation that started from my script.

## Where to find each result in Lean

Start with `main` in [`Crisis.lean`](lean/Crisis.lean): it states the crisis theorem with all constants included.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1 (fixed point) | `existsUnique_fixed`, `IsFixed.hasDerivAt`, `IsFixed.attracting_iff` | `Crisis.lean` |
| Lemma 2 | `R_strictMonoOn` | `Crisis.lean` |
| Lemma 3 | `multiplier_gt_one` | `Crisis.lean` |
| Theorem 4 (2-cycle) | `exists_cycle`, `IsCycle.unique`, `IsCycle.repelling`, `no_cycle` | `Crisis.lean` |
| Theorem 4 (continuity, limits) | `continuousOn_b`, `tendsto_b_zero`, `tendsto_b_c1` | `CrisisMore.lean` |
| Corollary 5 | `tendsto_fixed_all` | `CrisisMore.lean` |
| Theorem 6 (crisis) | `main`, `existsUnique_crisis`, `K_invariant` | `Crisis.lean` |
| Theorem 6, $f(K) \not\subset K$ | `not_K_invariant` | `CrisisMore.lean` |
| Theorem 7 (entropy) | `entropy_crisis`, `entropy_below` | `CrisisEntropy.lean` |
| Theorem 7 (periodic points) | `Setup.exists_periodic`, `Setup.infinite_periodic` | `CrisisEntropy.lean` |
| Proposition 9 (expansion) | `expansion` | `Dynamics/Expansion.lean` |
| Lemma 10 (Lasota–Yorke, uniform constants) | `lasota_yorke`, `uniform` | `Dynamics/Transfer.lean`, `Dynamics/Uniform.lean` |
| Lemma 11 (covering) | `near_cyl`, `escape` | `Dynamics/Holes.lean` |
| Theorem 12 (attractor at the crisis) | `attractor` | `Dynamics/Attractor.lean` |
| Theorem 13 (below the crisis) | `below_crisis`, `existsUnique_q` | `Dynamics/BelowCrisis.lean` |
| Theorem 14 (lifetimes) | `lifetime_bounds` | `Dynamics/Lifetime.lean` |
| Proposition 15 (entropy up to $c_1$) | `entropy_two`, `entropy_between` | `Dynamics/Horseshoe.lean` |
| Table 1 (digits) | `crisis_digits`, `t0_digits`, `c1_digits`, `crit_digits` | `CrisisDigits.lean` |

[`CheckAxioms.lean`](lean/CheckAxioms.lean) lists the axioms behind each of these. Only the three standard ones appear.

## Repository

| Path | Content |
|---|---|
| `paper/` | the note (`crisis.pdf`, `crisis.tex`) and its figure |
| `lean/` | the Lean 4 project; `EntropyTools.lean` holds two general entropy estimates, `Dynamics.lean` explains the files behind Section 6 |
| `scripts/certify.py` | independent check of the digits with interval arithmetic |
| `scripts/certify_expansion.py` | certifies the inequalities behind Section 6 with interval arithmetic |
| `scripts/verify.py` | recomputes the constants and tests the lemmas numerically |
| `scripts/numerics.py` | simulations: random starting points and the Lyapunov exponent |
| `scripts/make_figure.py` | draws the figure |
| `scripts/generate_digits.py` | writes the numerical part of `CrisisDigits.lean` |

## Run

Check the Lean proofs (needs [elan](https://github.com/leanprover/elan)). The workflow in `.github/workflows/lean.yml` does the same on every push.

```
cd lean
lake exe cache get
lake build
```

Run the scripts:

```
pip install -r requirements.txt
python scripts/certify.py
python scripts/certify_expansion.py
python scripts/verify.py
python scripts/numerics.py       # takes a few minutes
python scripts/make_figure.py
```

Build the note:

```
cd paper
latexmk -pdf crisis.tex
```

## License

- Code (`scripts/`, `lean/`, `.github/`): [MIT](LICENSE)
- Note and figure (`paper/`) and this README: [CC BY 4.0](LICENSE-CC-BY-4.0)
