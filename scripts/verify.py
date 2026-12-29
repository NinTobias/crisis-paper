"""Numerical check of the constants and lemmas in paper/crisis.tex (needs mpmath, numpy)."""
import mpmath as mpm
import numpy as np
from mpmath import mp, mpf, log, exp, findroot, lambertw

mp.dps = 40
L = lambda t: -log(t)
A = lambda t: t + 1 / L(t)
h = lambda t: t * L(t) * exp(-t)

# constants of the critical point and Theorem 1
Omega = lambertw(1).real
kappa = Omega * exp(-1 / Omega)
t0 = findroot(lambda t: (1 - t) * L(t) - 1, 0.26)
c1 = t0 * (1 - t0) * exp(t0)
print("x*    =", mpm.nstr(-1 / Omega, 18))
print("kappa =", mpm.nstr(kappa, 18))
print("t0    =", mpm.nstr(t0, 18))
print("c1    =", mpm.nstr(c1, 18))


def crisis(a, b, c):
    """(a, b) is the 2-cycle for c, and beta(c) = b."""
    return (b - c * exp(-a) * L(a),
            a - c * exp(-b) * L(b),
            b - c * exp(kappa * c) * L(kappa * c))


a, b, cstar = findroot(crisis, (mpf("0.0174"), mpf("0.826"), mpf("0.2073")))
print("c*    =", mpm.nstr(cstar, 18), " a =", mpm.nstr(a, 12), " b =", mpm.nstr(b, 12))
print("multiplier A(a)A(b) at c* =", mpm.nstr(A(a) * A(b), 10))

# Lemma 2: the polynomial-exponential inequality, on a grid
z = np.logspace(-3, 4, 1_000_001)
t = np.exp(-1 / z)
q = 0.5 * z**4 + t * z * (1 - z) * (1 - 2 * z) - 0.5 * t**2
print("min of LHS / z^4 =", (q / z**4).min(), "(proved: > 0.218)")

# Lemma 3 and Theorem 4: A(a)A(b) > 1 and c decreasing along the family h(a) = h(b)
mult, cs = [], []
for bb in np.linspace(float(t0) + 1e-3, 0.999, 150):
    bb = mpf(bb)
    H = h(bb)
    aa = findroot(lambda s: h(s) - H, (mpf(10) ** -30, t0), solver="anderson",
                  tol=1e-60, verify=False)
    mult.append(A(aa) * A(bb))
    cs.append(aa * exp(bb) / L(bb))
print("A(a)A(b) > 1 on the grid:", all(m > 1 for m in mult))
print("c decreasing in b:       ", all(x > y for x, y in zip(cs, cs[1:])))

# Section 6: the other 2-cycle {p, -N}
mu = lambda p, N: (1 / L(p) - p) * (N - 1 / log(N))
for name, m, guess in (("period doubling", -1, (0.0149, 1.19, 0.2795)),
                       ("fold", 1, (0.005, 6.0, 1.127))):
    r = findroot(lambda p, N, c: (p - c * exp(-N) * log(N),
                                  N - c * exp(p) * L(p), mu(p, N) - m), guess)
    print(f"{name}: c =", mpm.nstr(r[2], 16))
