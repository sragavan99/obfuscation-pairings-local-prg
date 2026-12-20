"""Checks the numbers that come from the construction's schedule (Definition 6.21): the saving
exponent log(alpha/gamma) = log u_{<=k}, the exponent delta of Theorem 9.9, the threshold
lambda_dir of the direct-branch test (Lemma 6.23), the grid-side ratios, and the lower bound on H.
These numbers are printed in Section 1.1 ('Concrete costs'), Section 2.3 ('The length'),
Section 6.8, Remark 11.12 and Section 13 ('Concrete parameters').

All logarithms are to base 2. Integers and fractions are exact; logarithms are enclosed between
two fractions by an integer series with a proved error bound, so every comparison is exact.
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


import math
from fractions import Fraction as F


# ---------------------------------------------------------------------------
# Certified enclosures of log2 x for an integer x >= 1.
# ln y = 2 atanh((y-1)/(y+1)) for y in [1, 2), and ln 2 = 2 atanh(1/3); atanh z = sum z^(2j+1)/(2j+1).
# The series is summed in fixed point with P fractional bits. With t_j the truncated values of
# 2^P z^(2j+1), we have t_j <= 2^P z^(2j+1) < t_j + 9/8 (as z^2 <= 1/9), so each of the J summed
# terms is low by less than 2.125 units of 2^-P, and the tail after the last nonzero t_j is below
# (9/8)^2 units. Hence [S, S + 3(J+1) + 4] (in units of 2^-P) encloses 2^P atanh z.
# ---------------------------------------------------------------------------
def atanh_enclosure(p, q, P):
    assert 0 <= 3 * p <= q
    one = 1 << P
    t = (one * p) // q
    S, j = 0, 0
    while True:
        S += t // (2 * j + 1)
        t = (t * p * p) // (q * q)
        j += 1
        if t == 0:
            break
    return F(S, one), F(S + 3 * (j + 1) + 4, one)


def log2_enclosure(x, P=256):
    """Fractions lo <= log2 x <= hi for an integer x >= 1."""
    e = x.bit_length() - 1
    num, den = x, 1 << e
    if num == den:
        return F(e), F(e)
    a_lo, a_hi = atanh_enclosure(num - den, num + den, P)
    l_lo, l_hi = atanh_enclosure(1, 3, P)
    return e + a_lo / l_hi, e + a_hi / l_lo


def log2_frac_enclosure(r, P=256):
    lo1, hi1 = log2_enclosure(r.numerator, P)
    lo2, hi2 = log2_enclosure(r.denominator, P)
    return lo1 - hi2, hi1 - lo2


def floor_c_log2(c, x):
    """floor(c log2 x) for a fraction c > 0 and an integer x >= 2 that is not a power of two.
    Then c log2 x is irrational, so tightening the enclosure always separates it from the integers."""
    P = 64 + max(1, c.numerator.bit_length() - c.denominator.bit_length())
    while True:
        lo, hi = log2_enclosure(x, P)
        a, b = c * lo, c * hi
        if a.numerator // a.denominator == b.numerator // b.denominator:
            return a.numerator // a.denominator
        P *= 2


def rounds_to(lo, hi, printed, decimals):
    """True if every value in [lo, hi] rounds to the printed decimal at the given number of decimals."""
    half = F(1, 2 * 10 ** decimals)
    return printed - half <= lo and hi < printed + half


def fmt(lo, hi, decimals=6):
    m = (lo + hi) / 2
    return f"{float(m):.{decimals}f}"


# ---------------------------------------------------------------------------
# Definition 6.21: u_k = 3^(k-1), u_nu = max{128*3^(nu-1), 64(u_{nu+1} - 2*3^(nu-1))} for nu < k,
# u_{<=k} = sum of the u_nu, gamma = alpha / u_{<=k}; beta_nu = gamma u_nu, rho_nu = 2 gamma 3^(nu-1).
# ---------------------------------------------------------------------------
def schedule(k):
    u = {k: 3 ** (k - 1)}
    for nu in range(k - 1, 0, -1):
        u[nu] = max(128 * 3 ** (nu - 1), 64 * (u[nu + 1] - 2 * 3 ** (nu - 1)))
    return u, sum(u.values())


def lambda_dir(k, alpha):
    """Lemma 6.23: lambda_dir = ceil(u_{<=k} log(2k) / (alpha 3^(k-1))) - 1, for 1/alpha an integer."""
    u, U = schedule(k)
    c = F(U) / (alpha * 3 ** (k - 1))
    x = 2 * k
    if x & (x - 1) == 0:
        theta = c * (x.bit_length() - 1)
        return math.ceil(theta) - 1, theta
    # theta irrational: ceil(theta) - 1 = floor(theta)
    return floor_c_log2(c, x), None


# --- Lemma 6.22: items (1)-(4) of the schedule, exactly, on a range of k and alpha --------------
def lemma_6_22_holds(k, alpha):
    u, U = schedule(k)
    g = alpha / U
    beta = {v: g * u[v] for v in range(1, k + 1)}
    rho = {v: 2 * g * 3 ** (v - 1) for v in range(1, k)}
    blt = {v: sum((beta[w] for w in range(1, v)), F(0)) for v in range(1, k + 2)}  # beta_{<v}
    ok = sum(beta.values()) == alpha and alpha - blt[k] == beta[k] == 3 ** (k - 1) * g
    rbar_lt = F(0)
    for v in range(1, k):
        ok &= u[v + 1] >= 3 ** v and u[v] >= 128 * 3 ** (v - 1) and 3 * u[v] >= 64 * u[v + 1]
        ok &= beta[v] > beta[v + 1] and rho[v] <= beta[v] / 64
        ok &= alpha - blt[v + 1] >= beta[v + 1] >= 3 ** v * g
        rbar = max(rho[v], beta[v + 1] - beta[v] / 64)
        ok &= rbar == rho[v]                                   # (3): rho-bar = rho
        ok &= rbar_lt == g * (3 ** (v - 1) - 1)                 # (3): rho-bar_{<v}
        gv = g + rbar_lt                                       # gamma_v
        ok &= gv == 3 ** (v - 1) * g == rho[v] / 2              # (4)
        ok &= gv <= beta[v] / 128 and 6 * gv <= 7 * beta[v] / 128 - rho[v] / 2
        ok &= 3 * gv <= alpha - blt[v + 1]
        ok &= gv <= min(alpha - blt[v + 1], beta[v] / 128, 7 * beta[v] / 128 - rho[v] / 2, rho[v] / 2)  # (T)
        rbar_lt += rbar
    gk = g + rbar_lt
    ok &= gk == beta[k] == alpha - blt[k]
    ok &= beta[1] <= 1 and all(rho[v] <= 1 for v in range(1, k))  # (A)
    return ok


ALPHAS = [F(1, 2), F(1, 3), F(1, 4), F(1, 5), F(1, 9)]
KS = range(1, 61)
check("Lemma 6.22 (1)-(4)",
      "u_{nu+1} >= 3^nu, u_nu >= 128*3^(nu-1), u_nu >= (64/3)u_{nu+1}, rho_nu <= beta_nu/64, sum beta = alpha, "
      "rho-bar = rho, gamma_nu = 3^(nu-1) gamma, (A) and (T); exact, k = 1..60, alpha in {1/2,1/3,1/4,1/5,1/9}",
      all(lemma_6_22_holds(k, a) for k in KS for a in ALPHAS))

# Lemma 6.22 (5) and Lemma 6.23: Direct <=> M^(3^(k-1)) < (2k)^(u/alpha) <=> log M <= lambda_dir,
# compared by integer powering on small cases (M = 2^lam).
ok = True
n = 0
for k in range(1, 5):
    u, U = schedule(k)
    for inv_alpha in range(2, 6):
        alpha = F(1, inv_alpha)
        lam_d, _ = lambda_dir(k, alpha)
        rhs = (2 * k) ** (U * inv_alpha)           # (2k)^(u_{<=k}/alpha)
        for lam in range(0, 800):
            # Direct <=> k M^{-(alpha - beta_{<k})} > 1/2 with alpha - beta_{<k} = 3^(k-1) gamma (Lemma 6.22 (2))
            direct = (2 ** (lam * 3 ** (k - 1))) < rhs
            ok &= direct == (lam <= lam_d)
            n += 1
check("Lemma 6.23", "Direct <=> log M <= lambda_dir, by integer powering for k = 1..4, 1/alpha = 2..5, log M < 800",
      ok, f"{n} cases")

# --- Lemma 6.23: the printed example k = 8, alpha = 1/3 --------------------------------------------
u8, U8 = schedule(8)
check("Lemma 6.23, proof", "u_{<=k} = 6 480 029 755 539 211 for k = 8", U8 == 6480029755539211, U8)
theta8 = F(U8 * 4, 1) / (F(1, 3) * 3 ** 7)   # log(2k) = log 16 = 4
check("Lemma 6.23, proof", "theta_dir = 12 u_{<=k} / 3^7 for k = 8, alpha = 1/3", theta8 == F(12 * U8, 3 ** 7))
lam8, _ = lambda_dir(8, F(1, 3))
check("Lemma 6.23", "lambda_dir = 35 555 718 823 260 for k = 8, alpha = 1/3", lam8 == 35555718823260, lam8)
check("Section 6.8, after Lemma 6.23",
      "at k = 8 (with alpha = 1/3 as in Lemma 6.23) the recursive branch starts when log M exceeds about 3.6*10^13",
      round(F(lam8, 10 ** 12)) == 36, f"{lam8:.4e}")

# --- Section 6.8, after Definition 6.21: log(alpha/gamma) = log u_{<=k} -------------------------
for k, printed in [(6, F(3735, 100)), (30, F(21939, 100))]:
    u, U = schedule(k)
    lo, hi = log2_enclosure(U)
    check("Section 6.8, after Definition 6.21",
          f"log(alpha/gamma) = log u_(<=k) is about {float(printed):.2f} at k = {k}",
          rounds_to(lo, hi, printed, 2), fmt(lo, hi))

# --- Remark 11.12: d = 5, tau in (1/2, 1] gives k = 30, b = 3, alpha = 1/4 (Definition 3.17) -------
# b = floor(1/tau) + 2 and alpha = 1/(b+1). For tau in (1/2, 1], 1/tau lies in [1, 2), so b = 3.
taus = [F(1)] + [F(1, 2) + F(i, 1000) for i in range(1, 500)] + [F(1, 2) + F(1, 10 ** 9)]
ok = all(1 // t + 2 == 3 for t in taus) and all(F(1, (1 // t + 2) + 1) == F(1, 4) for t in taus)
check("Remark 11.12", "d = 5 gives k = 6d = 30; tau in (1/2, 1] gives b = floor(1/tau) + 2 = 3 and alpha = 1/(b+1) = 1/4",
      6 * 5 == 30 and ok, "tau = 1, 1/2 + 10^-9 and 499 rationals between")

K, ALPHA = 30, F(1, 4)
u30, U30 = schedule(K)
lo, hi = log2_enclosure(U30)
check("Remark 11.12", "log(alpha/gamma) ~ 219.39", rounds_to(lo, hi, F(21939, 100), 2), fmt(lo, hi))
glo, ghi = log2_frac_enclosure(ALPHA / U30)
check("Remark 11.12", "gamma ~ 2^-221.39", rounds_to(-ghi, -glo, F(22139, 100), 2), "2^-" + fmt(-ghi, -glo))
dlo, dhi = log2_frac_enclosure(ALPHA / U30 / 4)
check("Remark 11.12", "delta = gamma/4 < 2^-223", dhi < -223, "2^-" + fmt(-dhi, -dlo))
check("Remark 11.12", "delta = gamma/4 < 2^-223 (exact: 4/gamma = 16 u_(<=k) > 2^223)", 16 * U30 > 2 ** 223)
check("Section 1.1, 'Concrete costs'", "delta < 2^-223 for d = 5 and tau in (1/2, 1]", 16 * U30 > 2 ** 223)
check("Section 13, 'Concrete parameters'", "log(alpha/gamma) ~ 219.39 and delta = gamma/4 < 2^-223",
      rounds_to(lo, hi, F(21939, 100), 2) and 16 * U30 > 2 ** 223, fmt(lo, hi))

lam30, _ = lambda_dir(K, ALPHA)
check("Remark 11.12", "lambda_dir has 178 bits (k = 30, alpha = 1/4)", lam30.bit_length() == 178,
      f"lambda_dir = {lam30}")
check("Section 1.1, 'Concrete costs'", "lambda_dir has 178 bits at the same parameters", lam30.bit_length() == 178)
# The value of lambda_dir found above also satisfies the defining inequalities, checked with an
# enclosure of log 60: lam30 < theta < lam30 + 1, theta = u log 60 / (alpha 3^29).
c30 = F(U30) / (ALPHA * 3 ** (K - 1))
l60lo, l60hi = log2_enclosure(60, 512)
check("Lemma 6.23 at k = 30, alpha = 1/4", "lambda_dir = floor(theta_dir), enclosure of log 60 separates theta_dir from the integers",
      lam30 < c30 * l60lo and c30 * l60hi < lam30 + 1)

# General formula log(alpha/gamma) ~ 7 + 7.585(k-2) (Remark 11.12, Section 2.3).
worst = F(0)
for k in range(2, 101):
    u, U = schedule(k)
    lo, hi = log2_enclosure(U, 128)
    approx = 7 + F(7585, 1000) * (k - 2)
    worst = max(worst, abs((lo + hi) / 2 - approx))
check("Remark 11.12 and Section 2.3", "log(alpha/gamma) ~ 7 + 7.585(k-2): largest deviation for k = 2..100 is below 0.05",
      worst < F(5, 100), f"{float(worst):.4f}")
lo192, hi192 = log2_enclosure(192)
check("Section 13, 'Concrete parameters'", "each further address adds about 7.585 ~ log(64*3) bits",
      rounds_to(lo192, hi192, F(7585, 1000), 3), fmt(lo192, hi192, 5))
inc = []
for k in (10, 30, 60):
    _, Ua = schedule(k)
    _, Ub = schedule(k + 1)
    a1, a2 = log2_frac_enclosure(F(Ub, Ua), 128)
    inc.append(float((a1 + a2) / 2))
check("Section 13, 'Concrete parameters'", "log u_(<=k+1) - log u_(<=k) is about 7.585",
      all(abs(x - 7.585) < 0.01 for x in inc), ", ".join(f"{x:.4f}" for x in inc))
l30lo, l30hi = log2_enclosure(U30)
check("Section 2.3, 'The length'", "log(alpha/gamma) is about 219 for d = 5 (k = 6d = 30)",
      rounds_to(l30lo, l30hi, F(219), 0), fmt(l30lo, l30hi, 2))

# Grid sides: B_{nu+1} ~ B_nu^(u_{nu+1}/u_nu). "About the 64th root of the previous one (the 43rd at the
# last step)"; "the matching exponents triple": rho_{nu+1}/rho_nu = 3.
for k in (6, 8, 30):
    u, U = schedule(k)
    ratios = [F(u[v], u[v + 1]) for v in range(1, k - 1)]
    last = F(u[k - 1], u[k])
    check("Section 2.3, 'The length', and Section 6.8 before Definition 6.21",
          f"each grid side is about the 64th root of the previous one (the 43rd at the last step), k = {k}",
          all(F(63) < r <= 64 for r in ratios) and last == F(128, 3) and round(last) == 43,
          f"u_nu/u_(nu+1) in [{float(min(ratios)) if ratios else 64:.3f}, {float(max(ratios)) if ratios else 64:.3f}], last {float(last):.3f}")
check("Section 2.3, 'The length', and Section 13", "the matching exponents triple from one round to the next",
      all(F(2 * 3 ** v, 2 * 3 ** (v - 1)) == 3 for v in range(1, 40)))

# --- Remark 11.12, third item: H >= 4E_*/gamma > 2^236 --------------------------------------------
# Lemma 9.6: E_l = 2^9 j_p, so 4 E_l = 2^11 j_p. Definition 9.8: E_* = 2 + E_1 + 8 jbar (b+1) > E_1,
# and E_1 >= 4 E_l. With j_p >= 6 (Lemma 3.18) and 1/gamma = 4 u_(<=k):
# 4 E_*/gamma > 4 * 2^11 * 6 * 4 u_(<=k) = 2^15 * 6 * u_(<=k).
jp = 6
check("Remark 11.12", "4E_l = 2^11 j_p (E_l = 2^9 j_p of Lemma 9.6)", 4 * 2 ** 9 == 2 ** 11)
bound = 4 * (2 ** 11 * jp) * (4 * U30)
check("Remark 11.12", "H >= 4E_*/gamma > 2^236 (with E_* > 2^11 j_p, j_p >= 6)", bound >= 2 ** 236,
      "log(4 * 2^11 * 6 / gamma) = " + fmt(*log2_enclosure(bound), 3))

finish()
