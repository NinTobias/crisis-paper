"""Certified enclosures of the constants in paper/crisis.tex, by interval arithmetic (needs mpmath).

Every quantity below is an interval that contains the true value, with outward rounding.
A sign change between two end points then proves that the constant lies between them; that it is
the only one is proved in the paper (Theorems 1 and 6) and in lean/Crisis.lean.
"""
from mpmath import iv, mp, mpf

iv.dps = 60
mp.dps = 60
one = iv.mpf(1)


def L(t):
    return -iv.log(t)


def h(t):
    return t * L(t) * iv.exp(-t)


def positive(x):
    return x.a > 0


def negative(x):
    return x.b < 0


def enclose(g, digits, places):
    """[digits, digits + 1] * 10^-places, after checking g < 0 at the left and g > 0 at the right."""
    lo = iv.mpf(digits) / iv.mpf(10) ** places
    hi = iv.mpf(digits + 1) / iv.mpf(10) ** places
    assert negative(g(lo)) and positive(g(hi)), "no certified sign change"
    return iv.mpf([lo.a, hi.b])


# omega constant: w e^w = 1, and x e^x is increasing on (0, oo)
W = enclose(lambda w: w * iv.exp(w) - 1, 567143290409783872999968662210355549753, 39)
kappa = W * iv.exp(-one / W)
x_crit = -one / W
assert x_crit.a > mpf("-1.763222834351897") and x_crit.b < mpf("-1.763222834351896")
print("x* in -1.763222834351896 - [0, 1e-15]")

# t0: A(t) = t + 1/L(t) = 1, and A is increasing on (0, 1)
enclose(lambda t: t + one / L(t) - 1, 259246356648304, 15)
print("t0 in 0.259246356648304 + [0, 1e-15]")

# c1 = t0 (1 - t0) e^t0, increasing in t0 on (0, 1/2): evaluate with a narrower enclosure of t0
g = lambda t: t + one / L(t) - 1
lo, hi = mpf("0.259246356648304"), mpf("0.259246356648305")
for _ in range(80):
    m = (lo + hi) / 2
    if negative(g(iv.mpf(m))):
        lo = m
    elif positive(g(iv.mpf(m))):
        hi = m
    else:
        break
t = iv.mpf([lo, hi])
c1 = t * (1 - t) * iv.exp(t)
assert c1.a > mpf("0.248871817846781") and c1.b < mpf("0.248871817846782")
print("c1 in 0.248871817846781 + [0, 1e-15]")


def G(c):
    """h(phi(beta)) - h(beta) with beta = beta(c), as in Section 8; it vanishes exactly at the crisis."""
    beta = c * iv.exp(kappa * c) * L(kappa * c)
    a = c * iv.exp(-beta) * L(beta)
    assert beta.a > t.b and beta.b < 1 and a.a > 0 and a.b < t.a      # t0 < beta < 1, 0 < a < t0
    return h(a) - h(beta)


cstar = enclose(G, 2073314231848433764952324, 25)
print("c* in 0.2073314231848433764952324 + [0, 1e-25]")

# the 2-cycle {-a, -b} at c*, where b = beta(c*), and its multiplier A(a) A(b)
b = cstar * iv.exp(kappa * cstar) * L(kappa * cstar)
a = cstar * iv.exp(-b) * L(b)
mult = (a + one / L(a)) * (b + one / L(b))
assert a.a > mpf("0.0173682734") and a.b < mpf("0.0173682735")
assert b.a > mpf("0.8258678978") and b.b < mpf("0.8258678979")
assert mult.a > mpf("1.598472") and mult.b < mpf("1.598473")
print("a  in 0.0173682734 + [0, 1e-10], b in 0.8258678978 + [0, 1e-10], A(a)A(b) in 1.598472 + [0, 1e-6]")
