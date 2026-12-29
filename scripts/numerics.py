"""Simulations for paper/crisis.tex: the fate of random starting points (compare Theorem 13)
and the Lyapunov exponent in Section 7 (needs numpy, scipy)."""
import numpy as np
from scipy.optimize import brentq

CSTAR, T0 = 0.207331423184843376, 0.259246356648305
KAPPA = 0.0972601312276394
rng = np.random.default_rng(1)


def f(x, c):
    return c * np.exp(x) * np.log(np.abs(x))


def h(t):
    return -t * np.log(t) * np.exp(-t)


def cycle(c):
    """(a, b) of the repelling 2-cycle {-a, -b}, via the curve h(a) = h(b)."""
    partner = lambda b: brentq(lambda t: h(t) - h(b), 1e-14, T0, xtol=1e-16)
    b = brentq(lambda q: partner(q) * np.exp(q) / -np.log(q) - c, T0 + 1e-6, 1 - 1e-7)
    return partner(b), b


# 1. fate of random starting points in K
for c in (0.05, 0.10, 0.15, 0.19, 0.205, 0.2072, 0.2074, 0.21, 0.23, 0.245, 0.2488):
    a, b = cycle(c)
    n = 50000
    x = np.concatenate([-np.exp(rng.uniform(np.log(b) + 1e-7, np.log(20), n)),
                        -a * np.exp(rng.uniform(np.log(1e-6), -1e-7, n)),
                        rng.uniform(1e-9, KAPPA * c, n)])
    total, steps = len(x), 0
    while len(x) and steps < 20000:
        x = f(x, c)
        x = x[~((x > -b) & (x < -a))]
        steps += 1
    print(f"c = {c}: {total - len(x)} of {total} starts entered the basin (after {steps} steps)")

# 2. Lyapunov exponent at the crisis
a, b = cycle(CSTAR)
x = -np.exp(rng.uniform(np.log(0.83), np.log(3), 20000))
acc = []
for k in range(4000):
    if k >= 1000:
        acc.append(np.log(np.abs(CSTAR * np.exp(x) * (np.log(np.abs(x)) + 1 / x))).mean())
    x = f(x, CSTAR)
    lost = (x > -b) & (x < -a)                 # rounding errors only: redraw
    x[lost] = -np.exp(rng.uniform(np.log(0.83), np.log(3), lost.sum()))
print("Lyapunov exponent at c*:", np.mean(acc))
