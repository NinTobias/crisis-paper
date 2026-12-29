"""Writes the generated section of lean/CrisisDigits.lean (needs mpmath).

The script chooses rational bounds with high-precision arithmetic and emits Lean lemmas that state
them. Nothing here has to be trusted: Lean checks every bound in exact rational arithmetic, and a
wrong bound would simply not compile.

    python generate_digits.py            rewrite the section in place
    python generate_digits.py --check    only test that the file is up to date
"""

import sys
from pathlib import Path

from mpmath import mp, mpf, exp, log, lambertw, floor, ceil, findroot
from fractions import Fraction as Fr

mp.dps = 80
D = 40


def dn(x, d=D):
    return Fr(int(floor(x * mpf(10) ** d)), 10**d)


def up(x, d=D):
    return Fr(int(ceil(x * mpf(10) ** d)), 10**d)


def m(q):
    return mpf(q.numerator) / mpf(q.denominator)


def lit(q):  # exact decimal/rational literal
    return f"({q.numerator}/{q.denominator})"


out = []
cnt = [0]
N = 26


def ex(q, kind):
    """emit bound on exp q; returns (name, literal bound)"""
    mm = 1
    while m(q) / mm > mpf(1) / 4:
        mm *= 2
    v = exp(m(q))
    b = dn(v, D - 1) if kind == "lo" else up(v, D - 1)
    cnt[0] += 1
    nm = f"e{cnt[0]}"
    if kind == "lo":
        out.append(
            f"lemma {nm} : ({lit(b)} : ℝ) ≤ exp {lit(q)} := by\n  have := exp_ge_of_check {lit(q)} {mm} {N} {lit(b)} (by decide +kernel); push_cast at this; exact this\n"
        )
    else:
        out.append(
            f"lemma {nm} : exp {lit(q)} ≤ ({lit(b)} : ℝ) := by\n  have := exp_le_of_check {lit(q)} {mm} {N} {lit(b)} (by decide +kernel); push_cast at this; exact this\n"
        )
    return nm, b


w = lambertw(1).real
w1, w2 = dn(w), up(w)
E1, _ = ex(w1, "hi")
E2, _ = ex(w2, "lo")
out.append(f"""lemma w_bounds {{w : ℝ}} (W : IsOmega w) : {lit(w1)} ≤ w ∧ w ≤ {lit(w2)} := by
  constructor
  · by_contra h; push Not at h
    have h1 : exp w ≤ exp {lit(w1)} := exp_le_exp.mpr h.le
    have h2 := {E1}
    have h3 := W.eq
    have h4 : w * exp w < {lit(w1)} * exp {lit(w1)} := mul_lt_mul h h1 (exp_pos _) (by norm_num)
    have h5 : ({lit(w1)} : ℝ) * exp {lit(w1)} ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by norm_num)
    linarith
  · by_contra h; push Not at h
    have h1 : exp {lit(w2)} ≤ exp w := exp_le_exp.mpr h.le
    have h2 := {E2}
    have h3 := W.eq
    have h4 : {lit(w2)} * exp {lit(w2)} < w * exp w := mul_lt_mul h h1 (exp_pos _) W.pos.le
    have h5 : (1 : ℝ) ≤ {lit(w2)} * exp {lit(w2)} :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    linarith
""")
kap = w * exp(-1 / w)
k1, k2 = dn(kap, 38), up(kap, 38)
u1, u2 = up(1 / m(w1)), dn(1 / m(w2))
E1, b1 = ex(u1, "hi")
E2, b2 = ex(u2, "lo")
out.append(
    f"""lemma kap_bounds {{w : ℝ}} (W : IsOmega w) : {lit(k1)} ≤ kap w ∧ kap w ≤ {lit(k2)} := by
  obtain ⟨h1, h2⟩ := w_bounds W
  have hw := W.pos
  unfold kap; rw [exp_neg]
  constructor
  · have h3 : 1 / w ≤ {lit(u1)} := by
      rw [div_le_iff₀ hw]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ {lit(u1)}))
    have h4 : exp (1 / w) ≤ {lit(b1)} := (exp_le_exp.mpr h3).trans {E1}
    rw [← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    calc ({lit(k1)} : ℝ) * exp (1 / w) ≤ {lit(k1)} * {lit(b1)} :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ {lit(w1)} := by norm_num
      _ ≤ w := h1
  · have h3 : {lit(u2)} ≤ 1 / w := by
      rw [le_div_iff₀ hw]
      exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ {lit(u2)})).trans (by norm_num)
    have h4 : {lit(b2)} ≤ exp (1 / w) := {E2}.trans (exp_le_exp.mpr h3)
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    calc w ≤ {lit(w2)} := h2
      _ ≤ {lit(k2)} * {lit(b2)} := by norm_num
      _ ≤ {lit(k2)} * exp (1 / w) := mul_le_mul_of_nonneg_left h4 (by norm_num)
"""
)


def sign(c, name, below):
    L = lambda t: -log(t)
    C = m(c)
    d = 38
    l1, l2 = dn(L(C), d), up(L(C), d)
    x1, x2 = dn(m(k1) * C, d), up(m(k2) * C, d)
    Ex1, X1 = ex(x1, "lo")
    Ex2, X2 = ex(x2, "hi")
    B1 = dn(C * m(X1) * (m(w1) + 1 / m(w2) + m(l1)), 36)
    B2 = up(C * m(X2) * (m(w2) + 1 / m(w1) + m(l2)), 36)
    q1, q2 = dn(L(m(B2)), d), up(L(m(B1)), d)
    EB1, YB1 = ex(B1, "lo")
    EB2, YB2 = ex(B2, "hi")
    A1 = dn(C * m(q1) / m(YB2), 36)
    A2 = up(C * m(q2) / m(YB1), 36)
    g1, g2 = dn(L(m(A2)), 32), up(L(m(A1)), 32)
    El1, _ = ex(l1, "hi")
    El2, _ = ex(l2, "lo")
    Eq1, _ = ex(q1, "hi")
    Eq2, _ = ex(q2, "lo")
    Eg1, _ = ex(g1, "hi")
    Eg2, _ = ex(g2, "lo")
    if below:
        EA1, YA1 = ex(A1, "lo")
        assert C * m(g2) / m(YA1) < m(B1), C * m(g2) / m(YA1) - m(B1)
        concl = f"{lit(c)} * r ({lit(c)} * r (beta w {lit(c)})) < beta w {lit(c)}"
        fin = f"""  refine lt_of_le_of_lt h4 (lt_of_lt_of_le ?_ h1)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) {EA1}) (by norm_num)) (by norm_num)"""
    else:
        EA2, YA2 = ex(A2, "hi")
        assert C * m(g1) / m(YA2) > m(B2)
        concl = f"beta w {lit(c)} < {lit(c)} * r ({lit(c)} * r (beta w {lit(c)}))"
        fin = f"""  refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ h3)
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) {EA2}) (by norm_num))"""
    out.append(f"""lemma {name} {{w : ℝ}} (W : IsOmega w) :
    ({lit(B1)} ≤ beta w {lit(c)} ∧ beta w {lit(c)} ≤ {lit(B2)}) ∧
    {concl} := by
  obtain ⟨hw1, hw2⟩ := w_bounds W
  obtain ⟨hk1, hk2⟩ := kap_bounds W
  obtain ⟨h1, h2, h3, h4⟩ := chain (c := {lit(c)}) (B1 := {lit(B1)}) (B2 := {lit(B2)})
    (l1 := {lit(l1)}) (l2 := {lit(l2)}) (x1 := {lit(x1)}) (x2 := {lit(x2)})
    (q1 := {lit(q1)}) (q2 := {lit(q2)}) (A1 := {lit(A1)}) (A2 := {lit(A2)})
    (g1 := {lit(g1)}) (g2 := {lit(g2)})
    W (by norm_num) hw1 hw2 (by norm_num) hk1 hk2
    ((mul_le_mul_of_nonneg_left {El1} (by norm_num)).trans (by norm_num))
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left {El2} (by norm_num)))
    (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left {Ex1} (by norm_num)) (by norm_num)))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left {Ex2} (by norm_num)) (by norm_num)).trans (by norm_num))
    (by norm_num) (by norm_num)
    ((mul_le_mul_of_nonneg_left {Eq1} (by norm_num)).trans (by norm_num))
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left {Eq2} (by norm_num)))
    (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) {EB2}) (by norm_num)))
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) {EB1}) (by norm_num)).trans (by norm_num))
    (by norm_num) (by norm_num)
    ((mul_le_mul_of_nonneg_left {Eg1} (by norm_num)).trans (by norm_num))
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left {Eg2} (by norm_num)))
    (by norm_num) (by norm_num)
  refine ⟨⟨h1, h2⟩, ?_⟩
{fin}
""")


c_lo = Fr(2073314231848433764952324, 10**25)
c_hi = c_lo + Fr(1, 10**25)
sign(c_lo, "sign_lo", True)
sign(c_hi, "sign_hi", False)
# t0
t0 = findroot(lambda t: (1 - t) * (-log(t)) - 1, 0.26)
T1, T2 = dn(t0, 25), up(t0, 25)
m1, m2 = dn(-log(m(T1)), 35), up(-log(m(T2)), 35)
E1, _ = ex(m1, "hi")
E2, _ = ex(m2, "lo")
assert (1 - T1) * m1 > 1 and (1 - T2) * m2 < 1
E3, Y1 = ex(T1, "lo")
E4, Y2 = ex(T2, "hi")
c1 = t0 * (1 - t0) * exp(t0)
C1, C2 = dn(c1, 20), up(c1, 20)
out.append(f"""lemma t0_bounds {{t₀ : ℝ}} (ht : IsT0 t₀) : {lit(T1)} < t₀ ∧ t₀ < {lit(T2)} := by
  have hp1 : (0 : ℝ) < {lit(T1)} := by norm_num
  have hp2 : (0 : ℝ) < {lit(T2)} := by norm_num
  constructor
  · by_contra h; push Not at h
    have h1 := A_strictMonoOn.monotoneOn ⟨ht.pos, ht.lt_one⟩ ⟨hp1, by norm_num⟩ h
    rw [ht.A_eq] at h1
    have h2 : {lit(m1)} ≤ L {lit(T1)} := le_L_of hp1
      ((mul_le_mul_of_nonneg_left {E1} (by norm_num)).trans (by norm_num))
    have h3 : 1 / L {lit(T1)} ≤ 1 / {lit(m1)} := one_div_le_one_div_of_le (by norm_num) h2
    have h4 : ({lit(T1)} : ℝ) + 1 / {lit(m1)} < 1 := by norm_num
    unfold A at h1; linarith
  · by_contra h; push Not at h
    have h1 := A_strictMonoOn.monotoneOn ⟨hp2, by norm_num⟩ ⟨ht.pos, ht.lt_one⟩ h
    rw [ht.A_eq] at h1
    have h2 : L {lit(T2)} ≤ {lit(m2)} := L_le_of hp2
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left {E2} (by norm_num)))
    have h3 : 1 / {lit(m2)} ≤ 1 / L {lit(T2)} := one_div_le_one_div_of_le (L_pos hp2 (by norm_num)) h2
    have h4 : (1 : ℝ) < {lit(T2)} + 1 / {lit(m2)} := by norm_num
    unfold A at h1; linarith

lemma c1_bounds {{t₀ : ℝ}} (ht : IsT0 t₀) : {lit(C1)} < c1 t₀ ∧ c1 t₀ < {lit(C2)} := by
  obtain ⟨h1, h2⟩ := t0_bounds ht
  have e1 : {lit(Y1)} ≤ exp t₀ := {E3}.trans (exp_le_exp.mpr h1.le)
  have e2 : exp t₀ ≤ {lit(Y2)} := (exp_le_exp.mpr h2.le).trans {E4}
  have p1 : ({lit(T1)} : ℝ) * (1 - {lit(T1)}) ≤ t₀ * (1 - t₀) := by
    have : 0 ≤ (t₀ - {lit(T1)}) * (1 - t₀ - {lit(T1)}) := mul_nonneg (by linarith) (by linarith)
    linarith [this, mul_comm t₀ ({lit(T1)} : ℝ)]
  have p2 : t₀ * (1 - t₀) ≤ {lit(T2)} * (1 - {lit(T2)}) := by
    have : 0 ≤ ({lit(T2)} - t₀) * (1 - t₀ - {lit(T2)}) := mul_nonneg (by linarith) (by linarith)
    linarith [this, mul_comm t₀ ({lit(T2)} : ℝ)]
  unfold c1
  constructor
  · calc ({lit(C1)} : ℝ) < {lit(T1)} * (1 - {lit(T1)}) * {lit(Y1)} := by norm_num
      _ ≤ t₀ * (1 - t₀) * exp t₀ := mul_le_mul p1 e1 (by norm_num) (le_trans (by norm_num) p1)
  · calc t₀ * (1 - t₀) * exp t₀ ≤ {lit(T2)} * (1 - {lit(T2)}) * {lit(Y2)} :=
          mul_le_mul p2 e2 (exp_pos _).le (by norm_num)
      _ < {lit(C2)} := by norm_num
""")

START = "/-! ### Numerical bounds (generated) -/\n"
END = "\n/-! ### Results -/"
path = Path(__file__).resolve().parent.parent / "lean" / "CrisisDigits.lean"
old = path.read_text(encoding="utf-8")
head, rest = old.split(START)
tail = rest.split(END)[1]
new = head + START + "\n" + "\n".join(out) + END + tail
if "--check" in sys.argv:
    print("up to date" if new == old else "OUT OF DATE")
    sys.exit(new != old)
path.write_text(new, encoding="utf-8", newline="\n")
print("wrote", cnt[0], "bounds for exp to", path.name)
