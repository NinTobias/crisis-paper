# A boundary crisis of c·eˣ·ln|x|

[![Lean](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml/badge.svg)](https://github.com/NinTobias/crisis-paper/actions/workflows/lean.yml)

The map `f(x) = c * exp(x) * ln|x|` switches abruptly between chaos and a stable fixed point near `c = 0.2073`. This repository contains a short note that explains why, with proofs, and the code to check it.

![Bifurcation diagram of the map: the chaotic band ends where it meets the unstable 2-cycle at c* = 0.2073](crisis_figure.png)

*(a) Long-term behaviour of the critical orbit. The chaos ends where its edge (blue) meets the unstable 2-cycle (orange). (b) The second iterate at `c*`. (c) How long the chaos lasts just below `c*`.*

**Status:** draft, not peer reviewed. The proofs were produced with the AI system Claude (Anthropic). All theorems, including the entropy result and the digits of `c*`, are checked by Lean 4. The numerical observations in Section 6 of the note are not proved. No human expert has reviewed the note yet. Corrections are welcome: please open an issue.

## Main results

- The fixed point in (−1, 0) is attracting exactly for `c < c1 = t0(1−t0)e^t0 ≈ 0.248872`, where `(1−t0)·ln(1/t0) = 1`.
- For each such `c` there is exactly one 2-cycle in (−1, 0). It is always repelling.
- The critical orbit lands on this 2-cycle at exactly one parameter, `c* = 0.207331423184843…`. This is the crisis.
- At `c*` the map, extended to a compact interval, has topological entropy `½·ln 3` on an explicit invariant set.

We are not aware of earlier work on this family. If you know of any, please open an issue.

## Background

I came across this function a few years ago while playing with iterated maps, and it stuck with me. The parameter `c`, the proofs, the Lean code and the text were produced by Claude (Anthropic) in a conversation that started from my script.

## Files

| File | Content |
|---|---|
| `crisis.pdf`, `crisis.tex` | the note |
| `crisis_figure.pdf`, `crisis_figure.png` | its figure |
| `lean/Crisis.lean`, `lean/CrisisMore.lean` | Lean proofs: fixed point, 2-cycle, crisis (Theorems 1, 4 and 6) |
| `lean/EntropyTools.lean`, `lean/CrisisEntropy.lean` | Lean proofs: topological entropy (Theorem 7) |
| `lean/CrisisDigits.lean` | Lean proofs: the printed digits of the constants |
| `lean/CheckAxioms.lean` | lists the axioms behind every main theorem |
| `certify.py` | independent check of the digits with interval arithmetic |
| `verify.py` | recomputes the constants and tests the lemmas |
| `numerics.py` | the simulations that are not proved |
| `make_figure.py` | draws the figure |

## Run

```
pip install numpy scipy matplotlib mpmath
python certify.py
python verify.py
python numerics.py       # takes a few minutes
python make_figure.py
latexmk -pdf crisis.tex
```

Check the Lean proofs (needs [elan](https://github.com/leanprover/elan)):

```
cd lean
lake exe cache get
lake build
```

The workflow in `.github/workflows/lean.yml` does the same on every push.

## License

- Code (`*.py`, everything in `lean/` and `.github/`): [MIT](LICENSE)
- Note, figure and this README: [CC BY 4.0](LICENSE-CC-BY-4.0)
