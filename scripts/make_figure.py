"""Draws paper/crisis_figure.pdf and .png (needs numpy, scipy, matplotlib). Runs in a few seconds."""
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9,
                     "legend.fontsize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42})
CSTAR, A0, B0 = 0.207331423184843376, 0.0173682734336, 0.825867897828
C1, T0, XC = 0.248871817846782, 0.259246356648305, -1.7632228343519
KAPPA = 0.0972601312276394
BLUE, ORANGE, GREY = "#1D4ED8", "#C2410C", "#7A7A7A"


def f(x, c):
    return c * np.exp(x) * np.log(np.abs(x))


def h(t):
    return -t * np.log(t) * np.exp(-t)


# the unstable 2-cycle, as a curve parametrised by b
bs = np.linspace(T0 + 1e-4, 0.92, 500)
as_ = np.array([brentq(lambda t: h(t) - h(q), 1e-14, T0) for q in bs])
cb = as_ * np.exp(bs) / -np.log(bs)

fig = plt.figure(figsize=(6.5, 5.4), layout="constrained")
grid = fig.add_gridspec(2, 2, height_ratios=[1.15, 1])

# (a) bifurcation diagram of the critical orbit
ax = fig.add_subplot(grid[0, :])
cs = np.linspace(0.19, 0.262, 1800)
x = np.full(cs.size, XC)
for _ in range(3000):
    x = f(x, cs)
pts = []
for _ in range(300):
    x = f(x, cs)
    pts.append(x)
ax.plot(np.tile(cs, 300), np.ravel(pts), ls="none", marker=".", ms=1, mew=0,
        color=GREY, alpha=0.5, rasterized=True)
keep = cb > 0.19
ax.plot(cb[keep], -bs[keep], color=ORANGE, lw=1.6, ls="--")
ax.plot(cb[keep], -as_[keep], color=ORANGE, lw=1.6, ls="--")
cc = np.linspace(0.19, 0.262, 300)
ax.plot(cc, f(f(XC, cc), cc), color=BLUE, lw=1.6)
low = cc[cc <= C1]
ax.plot(low, [-brentq(lambda t: -c * np.exp(-t) * np.log(t) - t, 1e-9, 0.999) for c in low],
        color="black", lw=1.8)
ax.plot([CSTAR], [-B0], "o", ms=7, mfc="white", mec="black", mew=1.3, zorder=6)
ax.annotate("crisis at $c^*$", (CSTAR, -B0), (0.1935, -1.8), va="center", fontsize=8,
            arrowprops=dict(arrowstyle="-", lw=0.8, shrinkB=5))
ax.text(0.1905, -0.52, r"$-\beta(c)=f^2(x_*)$", color=BLUE, fontsize=8, va="center")
ax.text(0.2515, -0.25, "fixed point $-s$", fontsize=8, va="center")
ax.text(0.2515, -0.60, "unstable 2-cycle $-a,-b$", color="#9A3412", fontsize=8, va="center")
ax.text(0.2555, -2.25, "critical orbit", color="#555555", fontsize=8, va="center")
ax.set(xlim=(0.19, 0.2655), ylim=(-2.6, 0.12), xlabel="$c$", ylabel="$x$")

# (b) the graph of T = f o f at the crisis
bx = fig.add_subplot(grid[1, 0])
for q in (np.linspace(-9, XC, 600), -1 - np.logspace(np.log10(-XC - 1), -14, 900),
          -1 + np.logspace(-14, np.log10(1 - B0), 900)):
    bx.plot(q, f(f(q, CSTAR), CSTAR), color=BLUE, lw=1.5)
bx.plot([-9, -B0], [-9, -B0], color="#6B6B6B", lw=0.9, ls=":")
bx.axhline(-B0, color=ORANGE, lw=1.2, ls="--")
for q, label in ((-2.9, "$X_1$"), (-1.33, "$X_2$"), (-0.9, "$X_3$")):
    bx.text(q, -0.54, label, fontsize=8, ha="center", va="center")
bx.text(-3.5, -1.42, "$-b$: dashed line", color="#9A3412", fontsize=8, va="center")
bx.set(xlim=(-3.6, -0.72), ylim=(-5, -0.3), xlabel="$x$", ylabel="$T(x)=f^2(x)$")

# (c) mean lifetime of the chaotic transient below the crisis
rng = np.random.default_rng(7)
eps = np.logspace(-6, -2, 13)
tau = []
for e in eps:
    c = CSTAR - e
    b = brentq(lambda q: brentq(lambda t: h(t) - h(q), 1e-14, T0) * np.exp(q) / -np.log(q) - c,
               T0 + 1e-6, 0.99)
    a = brentq(lambda t: h(t) - h(b), 1e-14, T0)
    x = -np.exp(rng.uniform(np.log(1.0001 * b), np.log(3), 20000))
    for _ in range(60):                               # relax onto the transient
        x = f(x, c)
    x = x[~((x > -b) & (x < -a))]
    start, steps, exits = len(x), 0, 0
    while len(x) > 0.02 * start:                      # censored exponential estimate
        x = f(x, c)
        steps += len(x)
        out = (x > -b) & (x < -a)
        exits += out.sum()
        x = x[~out]
    tau.append(steps / exits)
tau = np.array(tau)
near = eps < 2e-5
print("lifetimes:", np.round(tau, 1))
print("slope for c*-c <= 1e-5:", np.polyfit(np.log(eps[near]), np.log(tau[near]), 1)[0])
cx = fig.add_subplot(grid[1, 1])
line = np.array([7e-7, 1.5e-2])
cx.loglog(line, tau[0] * (line / eps[0]) ** -0.5, color="#6B6B6B", lw=1.1, ls="--")
cx.loglog(eps, tau, "o", ms=4.5, color=BLUE)
cx.text(6e-5, 900, "slope $-1/2$", color="#555555", fontsize=8)
cx.set(ylim=(7, 6000), xlabel="$c^*-c$", ylabel="mean lifetime (steps)")

for axis, letter, dx in ((ax, "a", -0.075), (bx, "b", -0.19), (cx, "c", -0.19)):
    axis.text(dx, 1.03, letter, transform=axis.transAxes, fontweight="bold", fontsize=10)

out = Path(__file__).resolve().parent.parent / "paper"
fig.savefig(out / "crisis_figure.pdf", dpi=400, bbox_inches="tight")
fig.savefig(out / "crisis_figure.png", dpi=220, bbox_inches="tight")
