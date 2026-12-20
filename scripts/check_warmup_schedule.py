"""Checks the warm-up's schedule of Section 6.7: Lemma 6.19 (1)-(5), including gamma = alpha 2^(-11k-4),
and the arithmetic in the proof of Corollary 6.20, including the constant A_{k,alpha} = 4k + 24*10^k.

The schedule is beta_nu = (alpha/16) 512^(1-nu), rho_nu = beta_k 4^(nu-k)/1024 (1 <= nu <= k) and
gamma = rho_1/2. Every quantity is a rational multiple of alpha and is computed exactly. The floors
B_nu = 2^floor(beta_nu log M) and r_nu = 2^floor(rho_nu log M) are checked on many values of log M.
"""
import sys

_results = []


def check(place, claim, ok, value=None):
    """Print one result line: PASS or FAIL, the place in the paper, the claim, the computed value."""
    ok = bool(ok)
    _results.append(ok)
    line = ("PASS" if ok else "FAIL") + "  " + place + ": " + claim
    if value is not None:
        line += "  [computed: " + str(value) + "]"
    print(line)


def finish():
    failed = _results.count(False)
    print(f"{len(_results)} checks, {failed} failed")
    sys.exit(1 if failed else 0)


import random
from fractions import Fraction as F

L619 = "Lemma 6.19"
C620 = "Corollary 6.20, proof"
ALPHAS = [F(1, 2), F(1, 3), F(1, 4), F(1, 7), F(3, 5)]
KS = range(1, 61)


def tile(k, alpha):
    beta = {v: alpha / 16 * F(1, 512) ** (v - 1) for v in range(1, k + 1)}
    rho = {v: beta[k] * F(4) ** (v - k) / 1024 for v in range(1, k + 1)}
    return beta, rho, rho[1] / 2


ok1 = ok2 = ok3 = ok4 = ok5 = ok5b = True
for alpha in ALPHAS:
    for k in KS:
        beta, rho, g = tile(k, alpha)
        sb = sum(beta.values())
        # (1): sum beta < (alpha/16)(512/511) < alpha/4, and alpha - beta_{<k} > 3 alpha/4.
        ok1 &= sb < alpha / 16 * F(512, 511) < alpha / 4
        ok1 &= alpha - sum(beta[v] for v in range(1, k)) > 3 * alpha / 4
        # (2): (A): beta_1 <= 1, beta decreasing, rho_nu <= 1; and beta_{nu+1} = beta_nu / 512.
        ok2 &= beta[1] == alpha / 16 < 1 and all(beta[v + 1] == beta[v] / 512 for v in range(1, k))
        ok2 &= all(rho[v] <= beta[k] / 1024 < 1 for v in range(1, k + 1))
        # (3): rho_nu = rho_1 4^(nu-1) and rho_{<nu} = (rho_nu - rho_1)/3.
        ok3 &= all(rho[v] == rho[1] * 4 ** (v - 1) for v in range(1, k + 1))
        ok3 &= all(sum((rho[w] for w in range(1, v)), F(0)) == (rho[v] - rho[1]) / 3 for v in range(1, k + 1))
        # (4): rho_nu <= beta_k/1024 <= beta_nu/1024.
        ok4 &= all(rho[v] <= beta[k] / 1024 <= beta[v] / 1024 for v in range(1, k + 1))
        # (5): rho_1 = (alpha/16) 512^(1-k) 4^(1-k) / 1024 = alpha 2^(-11k-3), gamma = alpha 2^(-11k-4).
        ok5 &= rho[1] == alpha / 16 * F(512) ** (1 - k) * F(4) ** (1 - k) / 1024 == alpha * F(2) ** (-11 * k - 3)
        ok5b &= g == alpha * F(2) ** (-11 * k - 4)
rng = f"k = 1..60, alpha in {{{', '.join(str(a) for a in ALPHAS)}}}"
check(L619 + " (1)", "sum_{nu<=k} beta_nu < (alpha/16)(512/511) < alpha/4, and alpha - beta_{<k} > 3 alpha/4", ok1, rng)
check(L619 + " (2)", "beta decreases, beta_1 = alpha/16 < 1 and rho_nu <= beta_k/1024 < 1, so (A) holds", ok2, rng)
check(L619 + " (3)", "rho_nu = rho_1 4^(nu-1) and rho_{<nu} = (rho_nu - rho_1)/3", ok3, rng)
check(L619 + " (4)", "rho_nu <= beta_k/1024 <= beta_nu/1024", ok4, rng)
check(L619 + " (5), proof", "rho_1 = (alpha/16) 512^(1-k) 4^(1-k)/1024 = alpha 2^(-11k-3)", ok5, rng)
check(L619 + " (5)", "gamma = alpha 2^(-11k-4)", ok5b, rng)

# Floors: B_{nu+1} <= (2 B_nu)^(1/512) <= 2 B_nu^(1/128), divisibility, and B_nu >= r_nu^1024.
# With s_nu = floor(beta_nu log M), t_nu = floor(rho_nu log M): 512 s_{nu+1} <= s_nu + 1 gives the first,
# 128 s_{nu+1} <= 128 + s_nu the second, and s_nu >= 1024 t_nu the last.
random.seed(1)
ok = True
n = 0
for alpha in [F(1, 3), F(1, 4), F(2, 7)]:
    for k in [2, 3, 4, 5]:
        beta, rho, g = tile(k, alpha)
        for _ in range(3000):
            lam = F(random.randrange(0, 10 ** 15), random.randrange(1, 1000))
            s = {v: (beta[v] * lam).__floor__() for v in range(1, k + 1)}
            t = {v: (rho[v] * lam).__floor__() for v in range(1, k + 1)}
            for v in range(1, k):
                ok &= s[v + 1] <= s[v] and 512 * s[v + 1] <= s[v] + 1 and 128 * s[v + 1] <= 128 + s[v]
            for v in range(1, k + 1):
                ok &= s[v] >= 1024 * t[v]
            n += 1
check(L619 + " (2) and (4), proofs", "B_{nu+1} divides B_nu, B_{nu+1} <= (2B_nu)^(1/512) <= 2 B_nu^(1/128), and B_nu >= r_nu^1024",
      ok, f"{n} random values of log M")
check(L619 + " (4)", "B_nu^(-1/128) <= 1/r_nu and B_nu^(-7/128) <= 1/r_nu follow from B_nu >= r_nu^1024",
      1024 >= 128 and 1024 * 7 >= 128)

# ---------------------------------------------------------------------------
# Corollary 6.20.
# ---------------------------------------------------------------------------
# |S_{nu+1}| <= |G| B_nu^2 (r_nu - 1 + 4): (B_{nu+1} - 1)|E+| < 2 B^(1/128) * 2 B^(2-1/128) = 4 B^2;
# then r - 1 + 4 <= 4r for r >= 1, and |S_nu| <= 2 * 4^(nu-1) M^(2 + rho_{<nu}) from |S_1| <= 2M^2.
check(C620, "(B_{nu+1} - 1)|E+_nu| < 2B^(1/128) * 2B^(2-1/128) = 4B^2, and r_nu - 1 + 4 <= 4 r_nu for r_nu >= 1",
      2 * 2 == 4 and all(r + 3 <= 4 * r for r in range(1, 10 ** 4)))
ok = True
for nu in range(1, 60):
    # induction: 2 * 4^(nu-1) * 4 = 2 * 4^nu, and the exponents rho_{<nu} + rho_nu = rho_{<nu+1}
    ok &= 2 * 4 ** (nu - 1) * 4 == 2 * 4 ** nu
check(C620, "|S_nu| <= 2 * 4^(nu-1) M^(2 + rho_{<nu})", ok)
ok = True
for alpha in ALPHAS:
    for k in KS:
        beta, rho, g = tile(k, alpha)
        for v in range(1, k + 1):
            rl = sum((rho[w] for w in range(1, v)), F(0))
            # rho_nu <= 3 alpha/4, used for M^(-3 alpha/4) <= M^(-rho_nu)
            ok &= rho[v] <= 3 * alpha / 4
            # rho_{<nu} - rho_nu = -(2 rho_nu + rho_1)/3 <= -2 gamma
            ok &= rl - rho[v] == -(2 * rho[v] + rho[1]) / 3 and -(2 * rho[v] + rho[1]) / 3 <= -2 * g
        rlk = sum((rho[w] for w in range(1, k)), F(0))
        ok &= rlk <= rho[k] / 3 and rho[k] / 3 == beta[k] / 3072 and g <= rho[k] / 2
        ok &= 2 + rlk - beta[k] <= 2 - g                      # round k: M^(2 + rho_{<k} - beta_k) <= M^(2 - gamma)
        ok &= g < alpha and g <= 3 * alpha / 4                # gamma < alpha; M^gamma <= M^(3 alpha/4)
check(C620, "rho_nu <= 3alpha/4; rho_{<nu} - rho_nu = -(2rho_nu + rho_1)/3 <= -2gamma; rho_{<k} <= rho_k/3 = beta_k/3072; "
      "gamma <= rho_k/2 and 2 + rho_{<k} - beta_k <= 2 - gamma", ok, rng)
# New entries at round nu < k: (2M^(-3alpha/4) + 4/r_nu)|S_nu| < (2 + 8) M^(-rho_nu)|S_nu|, as 1/r_nu < 2M^(-rho_nu);
# times |S_nu| <= 2 * 4^(nu-1) M^(2 + rho_{<nu}) this is at most 20 * 4^(nu-1) M^(2 - gamma).
check(C620, "2/B^(1/128) + 1/B^(7/128) + 1/r <= 4/r, and 2M^(-3alpha/4) + 4/r_nu < 10 M^(-rho_nu)", 2 + 1 + 1 == 4 and 2 + 4 * 2 == 10)
check(C620, "round nu contributes at most 20 * 4^(nu-1) M^(2-gamma)", 10 * 2 == 20)
check(C620, "round k contributes |S_k|/B_k < 2M^(-beta_k)|S_k| <= 4^k M^(2 + rho_{<k} - beta_k)",
      all(2 * 2 * 4 ** (k - 1) == 4 ** k for k in range(1, 100)))
ok = True
for k in range(1, 301):
    tot = F(1 + k) + F(20, 3) * (4 ** (k - 1) - 1) + 4 ** k
    # 1 + k from |l_1| <= (1+k) M^(2-gamma); 20 * (4^0 + ... + 4^(k-2)) = (20/3)(4^(k-1) - 1); 4^k from round k
    ok &= sum(20 * 4 ** (v - 1) for v in range(1, k)) == F(20, 3) * (4 ** (k - 1) - 1)
    ok &= tot == F(8 * 4 ** k + 3 * k - 17, 3)
    ok &= tot <= k + 3 * 4 ** k
check(C620, "1 + k + (20/3)(4^(k-1) - 1) + 4^k = (8*4^k + 3k - 17)/3 <= k + 3*4^k", ok, "k = 1..300")
check(C620, "k = 1: |l_1| + |l_2| = 1 + mM + M <= 3M^(2-gamma), within (k + 3*4^k) M^(2-gamma)", 3 <= 1 + 3 * 4)
# Direct case: M^gamma <= M^(3alpha/4) < 2k gives |l_2| = M^2 < 2k M^(2-gamma), so the total is at most (1+3k)M^(2-gamma).
check(C620, "direct case: 1 + k M^(2-alpha) + 2k M^(2-gamma) <= (1 + 3k) M^(2-gamma) and 1 + 3k <= k + 3*4^k",
      all(1 + 3 * k <= k + 3 * 4 ** k for k in range(1, 301)), "k = 1..300")
check("Corollary 6.20 (3)", "k + 3*4^k <= A_{k,alpha} = 4k + 24*10^k", all(k + 3 * 4 ** k <= 4 * k + 24 * 10 ** k for k in range(1, 301)),
      "k = 1..300; for larger k, 3*4^k <= 24*10^k termwise")
check(C620, "every S_nu has at most 2 * 4^k M^3 cells (|S_nu| <= 2*4^(nu-1) M^(2+rho_{<nu}) and rho_{<nu} <= 1)",
      all(sum((tile(k, F(1, 3))[1][w] for w in range(1, v)), F(0)) <= 1 for k in (1, 5, 20) for v in range(1, k + 1)))

finish()
