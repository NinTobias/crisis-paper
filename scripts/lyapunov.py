"""Estimates the Lyapunov exponent at c* that is quoted in Section 7 of paper/crisis.tex (needs numpy).

Averages ln|f'| over many orbits. By Theorem 12 almost every orbit gives the same limit.
"""
import numpy as np

CSTAR = 0.207331423184843376
B, A = 0.825867897828, 0.0173682734336          # the 2-cycle {-A, -B} at c*, see certify.py
rng = np.random.default_rng(1)


def f(x):
    return CSTAR * np.exp(x) * np.log(np.abs(x))


def start(n):
    return -np.exp(rng.uniform(np.log(0.83), np.log(3), n))


x = start(20000)
means = []
for k in range(4000):
    if k >= 1000:
        means.append(np.log(np.abs(CSTAR * np.exp(x) * (np.log(np.abs(x)) + 1 / x))).mean())
    x = f(x)
    lost = (x > -B) & (x < -A)                  # caused by rounding errors only: draw again
    x[lost] = start(lost.sum())
print("Lyapunov exponent at c*:", round(np.mean(means), 4))
