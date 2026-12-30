"""Certifies the numerical inequalities in Appendix A (proof of Proposition 9) of paper/crisis.tex (needs mpmath).

Everything is done with interval arithmetic and outward rounding.  Each function covers its whole
range of the variable by small intervals; the unbounded ends are treated by the monotonicity
arguments given in the comments.
"""
from mpmath import iv, mp, mpf

iv.dps = 30
mp.dps = 30
one = iv.mpf(1)


def box(lo, hi):
    return iv.mpf([lo, hi])


def digits(n, places):
    """The interval [n, n + 1] * 10^-places."""
    return iv.mpf([(iv.mpf(n) / iv.mpf(10) ** places).a, (iv.mpf(n + 1) / iv.mpf(10) ** places).b])


# Constants, proved in certify.py and in lean/CrisisDigits.lean.
CS = digits(207331423184843, 15)                        # c*
TS = digits(1763222834351896, 15)                       # t* = -x*
V = iv.exp(-TS) / TS * CS                               # v = Omega e^(-1/Omega) c*, Omega = 1/t*
LAM = iv.log(one / V)                                   # L(v) = ln(1/v)
B = CS * iv.exp(V) * LAM                                # b(c*) = beta(c*)
A = CS * iv.exp(-B) * iv.log(one / B)                   # a(c*)
M = TS + iv.log(TS)                                     # min of t - ln ln t
RHS = CS**2 * iv.exp(2 * V) / (1 - V * LAM) ** 2


def lower(x):
    return mpf(x.a)


def upper(x):
    return mpf(x.b)


def cover(low, lo, hi, step, target):
    """Check low(interval) > target on [lo, hi], halving intervals where needed; return the min."""
    worst, stack = mpf("inf"), []
    x = mpf(lo)
    while x < hi:
        y = min(x * (1 + mpf(step)), mpf(hi))
        stack.append((x, y, 0))
        x = y
    while stack:
        x, y, depth = stack.pop()
        value = low(box(x, y))
        if value > target:
            worst = min(worst, value)
        else:
            assert depth < 30, ("not certified near", x)
            m = (x + y) / 2
            stack += [(x, m, depth + 1), (m, y, depth + 1)]
    return worst


# ---------------------------------------------------------------------------------------------
# (I)  G(t) = (t - 1/ln t)^2 t (t - 1) / ((LAM + D)^3 D) > RHS for t > 1, t != t*,
#      where D(t) = t - ln ln t - M >= 0.
# ---------------------------------------------------------------------------------------------
def G_far(t):
    log = iv.log(t)
    D = t - iv.log(log) - M
    if not D.a > 0:
        return mpf("-inf")
    # t - 1/ln t increases, so its square is bounded by the end points
    lo = iv.mpf(t.a) - 1 / iv.log(iv.mpf(t.a))
    hi = iv.mpf(t.b) - 1 / iv.log(iv.mpf(t.b))
    if lo.a > 0:
        sq = lower(lo * lo)
    elif hi.b < 0:
        sq = lower(hi * hi)
    else:
        return mpf("-inf")
    return lower(iv.mpf(sq) * iv.mpf(t.a) * (iv.mpf(t.a) - 1) / ((LAM + D) ** 3 * D))


def G_near(t):
    """Near t*: t - 1/ln t = (t-t*)(1 + 1/(xi ln^2 xi)), D = (t-t*)^2 (1 + ln eta)/(eta ln eta)^2 / 2."""
    log = iv.log(t)
    D = t - iv.log(log) - M
    first = 1 + 1 / (t * log**2)
    second = (1 + log) / (t * log) ** 2 / 2
    return lower(iv.mpf(lower(first)) ** 2 * iv.mpf(t.a) * (iv.mpf(t.a) - 1)
                 / ((LAM + iv.mpf([0, upper(D)])) ** 3 * second))


# The bound needed is G > 1.19 RHS, and the subdivision is fine enough for G > 1.203 RHS.
need = upper(RHS)
target = need * mpf("1.203")
near = G_near(box(mpf("1.72"), mpf("1.81")))
g1 = cover(G_far, mpf("1.001"), mpf("1.72"), mpf("0.002"), target)
g2 = cover(G_far, mpf("1.81"), mpf(100), mpf("0.005"), target)
# t = 1 + s, 0 < s <= 1/1000: 1/ln t >= 1/s and 1/ln t <= (1 + s)/s, hence
#   G >= (1/s - 1 - s)^2 s / (LAM - M + 1 + 2 s + ln(1/s))^4 >= 0.996 / (s (k + ln(1/s))^4),
#   and s (k + ln(1/s))^4 increases for k + ln(1/s) > 4.
s = iv.mpf(1) / 1000
k = LAM - M + 1 + 2 * s
assert (k + iv.log(1 / s)).a > 4 and ((1 - s - s * s) ** 2).a > mpf("0.996")
g0 = lower(iv.mpf("0.996") / (s * (k + iv.log(1 / s)) ** 4))
# t >= 100: ln ln t > 1.5, so LAM + D < t + 0.1 and D < t; t - 1/ln t > t - 0.22.
assert (LAM - M - iv.log(iv.log(iv.mpf(100)))).b < mpf("0.1") and (1 / iv.log(iv.mpf(100))).b < 0.22
g3 = lower((1 - iv.mpf("0.22") / 100) ** 2 * (1 - iv.mpf(1) / 100) / (1 + iv.mpf("0.1") / 100) ** 3)
worst = min(near, g0, g1, g2, g3)
assert worst > target
# The window around t*: there the same bound gives |S'|^2 > 4.1 > 2.02^2.
window = cover(G_near, mpf("1.76"), mpf("1.766"), mpf("0.0002"), need * mpf("4.16"))
print("(I)   |S'|^2 >", mp.nstr(worst / need, 5), "on X1 and X2,")
print("      and |S'|^2 >", mp.nstr(window / need, 5), "for 1.76 <= t <= 1.766")

# ---------------------------------------------------------------------------------------------
# (II)  t^2 (t + z) / (c*^2 (t + ln(1/c*) + ln z)^3) > 1.44, t = e^(-1/z), for z >= z* = 1/L(b*).
#       The paper only needs 1.2 and proves it by hand from the weaker bound with 1 + ln(1/c*) + ln z.
# ---------------------------------------------------------------------------------------------
ZS = 1 / iv.log(1 / B)
LC = iv.log(1 / CS)


def ratio(z):
    lo, hi = iv.mpf(z.a), iv.mpf(z.b)
    t0, t1 = iv.exp(-1 / lo), iv.exp(-1 / hi)           # t increases with z
    return lower(t0**2 * (t0 + lo) / (CS**2 * (t1 + LC + iv.log(hi)) ** 3))


r1 = cover(ratio, lower(ZS), mpf(100), mpf("0.0005"), mpf("1.44"))
# z >= 100: t > 0.98, so the quotient exceeds 0.96 z / (c*^2 (1 + ln(1/c*) + ln z)^3), which increases
# since 1 + ln(1/c*) + ln z > 3.
l100 = iv.log(iv.mpf(100))
assert (1 + LC + l100).a > 3 and iv.exp(-iv.mpf(1) / 100).a > 0.98
r2 = lower(iv.mpf(96) / (CS**2 * (1 + LC + l100) ** 3))
assert min(r1, r2) >= mpf("1.44")
print("(II)  |S'|^2 >", mp.nstr(min(r1, r2), 6), "on X3")

# ---------------------------------------------------------------------------------------------
# Single numbers used in the proof.
# ---------------------------------------------------------------------------------------------
z = 1 / iv.log(1 / A)                                   # convexity of tau
q1, q2 = (ZS / (1 + ZS)) ** 2, A * iv.log(1 / A) + z
assert q1.a > mpf("0.70") and q2.b < mpf("0.32") and A.b < mpf(1) / 3
print("(III) (z*/(1+z*))^2 =", mp.nstr(lower(q1), 5), "and a* L(a*) + 1/L(a*) =", mp.nstr(upper(q2), 5))
# the constants in the last estimate
assert B.a > mpf("0.8257") and ZS.a > mpf("5.22") and (iv.mpf("1.2") * CS**2).b < mpf("0.0516")
assert (1 + LC + iv.log(iv.mpf("5.22"))).b < mpf("4.226")
low = [iv.mpf("0.68") * x for x in (iv.mpf("0.82") + iv.mpf("5.22"), iv.mpf("5.22"),
                                    iv.mpf("5.22") / 2, iv.mpf("5.22") / 6)]
u = iv.mpf("4.226")
high = [iv.mpf("0.0516") * x for x in (u**3, 3 * u**2, 3 * u, one)]
assert mpf("0.8257") ** 2 > mpf("0.68")
assert all(x.a > y.b for x, y in zip(low, high))
print("all inequalities certified")
