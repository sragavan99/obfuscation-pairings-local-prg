"""Checks the constants in the count of the construction's descent forest and of its list total:
the lengths before Lemma 6.24, Lemma 6.24 (digit parameters), Lemma 6.25 (cells), Lemma 6.27
(costs at a node), Lemma 6.28 (list total, with K_k = 2k^2 + 500k - 486) and Corollary 6.29 (c).

All comparisons are exact: fractional powers of 2 are compared after raising both sides to an
integer power, and identities in k are checked as polynomial identities.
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


from fractions import Fraction as F


# Polynomials in one variable as coefficient lists (lowest degree first), with exact arithmetic.
def padd(*ps):
    n = max(len(p) for p in ps)
    out = [F(0)] * n
    for p in ps:
        for i, c in enumerate(p):
            out[i] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def pscale(c, p):
    return padd([F(c) * x for x in p])


def pshift(p, t0):
    """Coefficients of q(s) = p(t0 + s)."""
    out = [F(0)]
    power = [F(1)]                    # (t0 + s)^i
    for c in p:
        out = padd(out, pscale(c, power))
        nxt = [F(0)] * (len(power) + 1)
        for i, a in enumerate(power):
            nxt[i] += a * t0
            nxt[i + 1] += a
        power = nxt
    return out


def nonneg_from(p, t0):
    """Sufficient test for p(t) >= 0 for all t >= t0: all coefficients of p(t0 + s) are >= 0."""
    return all(c >= 0 for c in pshift(p, t0))


S68 = "Section 6.8"

# ---------------------------------------------------------------------------
# Lengths fixed before Lemma 6.24.
# ---------------------------------------------------------------------------
# n_pay: one element of G_2 and two of G_1, each written as its encoding, then a 1, then zeros,
# to l_2 + 1 or l_1 + 1 bits.
ok = all((l2 + 1) + 2 * (l1 + 1) == l2 + 2 * l1 + 3 for l1 in range(1, 60) for l2 in range(1, 60))
check(S68 + ", before Lemma 6.24", "n_pay = l_2 + 2 l_1 + 3 bits for one G_2 element and two G_1 elements, each padded by one bit", ok)

# ---------------------------------------------------------------------------
# Lemma 6.24: e = least integer with 4^e >= r + 1, D = 2^e. Then D >= 2, D^2 <= 4r,
# and e <= ceil(log(2M+2)) whenever r <= M.
# ---------------------------------------------------------------------------
def digits(r):
    e = 0
    while 4 ** e < r + 1:
        e += 1
    return e, 2 ** e


ok = True
rs = list(range(1, 20001)) + [2 ** j for j in range(0, 400)]
for r in rs:
    e, D = digits(r)
    ok &= e >= 1 and D >= 2 and D * D <= 4 * r
check("Lemma 6.24", "D >= 2 and D^2 <= 4 r_nu", ok, "r = 1..20000 and r = 2^0..2^399")
# Section 2.4: a private sum is an integer in [0, r] (at most the size of its matching), so it has two
# digits in base D, and r + 1 <= D^2 <= 4r makes D about the square root of r.
ok = True
for r in rs:
    e, D = digits(r)
    ok &= r + 1 <= D * D <= 4 * r and all(divmod(v, D)[0] < D for v in (0, r))
check("Section 2.4, 'Levels'", "a sum in [0, r] has two digits in base D = 2^e, with sqrt(r) < D <= 2 sqrt(r)", ok,
      "r + 1 <= D^2 <= 4r for the same r")
ok = True
for M in [2 ** j for j in range(0, 300)]:
    for r in {1, 2, M // 2 if M > 1 else 1, M}:
        e, D = digits(r)
        logc = (2 * M + 2 - 1).bit_length()            # ceil(log(2M+2))
        ok &= e <= logc
check("Lemma 6.24, proof", "e < 1 + (1/2) log(M+1) <= log(2M+2), so e <= ceil(log(2M+2)), for r_nu <= M", ok,
      "M = 2^0..2^299")

# ---------------------------------------------------------------------------
# Lemma 6.25: W(S) = 4 L D^2 <= 4 A_M * 4 r = 16 A_M r; 1 + 2^(1/64) + 16 A_M P_p^2 <= F_M = 8 + 16 A_M P_p^2;
# the exponent of M: sum_{nu' < nu} rho_nu' = gamma (3^(nu-1) - 1), as rho_nu = 2 gamma 3^(nu-1).
# ---------------------------------------------------------------------------
check("Lemma 6.25", "W(S) = 4 L D^2 <= 16 A_M r_nu (with D^2 <= 4 r_nu and L = A_M)", 4 * 4 == 16)
# 1 + 2^(1/64) < 8  <=>  2^(1/64) < 7  <=>  2 < 7^64
check("Lemma 6.25, proof", "1 + 2^(1/64) < 8", 2 < 7 ** 64)
check("Lemma 6.25", "n_nu^cell <= 2 t_0 2^k F_M^(nu-1) M^(2 + gamma(3^(nu-1) - 1)): the exponents of M add to gamma(3^(nu-1) - 1)",
      all(sum(2 * 3 ** (v - 1) for v in range(1, nu)) == 3 ** (nu - 1) - 1 for nu in range(1, 80)))

# ---------------------------------------------------------------------------
# Lemma 6.27 (c): the four costs D Z + 32 L D Z + 2 e Z + L D (4|G| + 2|M_nu|) total at most
# (1 + 32 + 1/2 + 6) L D Z = 39.5 L D Z.
# ---------------------------------------------------------------------------
check("Lemma 6.27, proof", "1 + 32 + 1/2 + 6 = 39.5", 1 + 32 + F(1, 2) + 6 == F(79, 2))
# 4g + 2m <= 6gm for integers g, m >= 1: with g = 1 + a, m = 1 + b the difference is 2a + 4b + 6ab.
ok = all(4 * g + 2 * mm <= 6 * g * mm for g in range(1, 200) for mm in range(1, 200))
check("Lemma 6.27, proof", "4|G| + 2|M_nu| <= 6 Z_S when |G|, |M_nu| >= 1 (Z_S = |G||M_nu|)", ok,
      "6(1+a)(1+b) - 4(1+a) - 2(1+b) = 2a + 4b + 6ab")
# 2 e Z < L Z <= (1/2) L D Z uses 2e < L (Lemma 6.24) and D >= 2.
check("Lemma 6.27, proof", "2 e_S Z_S < L_S Z_S <= (1/2) L_S D_S Z_S, as 2e_S < L_S and D_S >= 2",
      all(digits(r)[1] >= 2 for r in range(1, 1000)))

# ---------------------------------------------------------------------------
# Lemma 6.28: 4 + 2 + 2^(1+1/128) + 39.5 (2^(1+7/128) + 4) < 249, by 2^(1/128) <= 1.0055 and
# 2^(7/128) <= 1.039.
# ---------------------------------------------------------------------------
a, b = F(10055, 10000), F(1039, 1000)
check("Lemma 6.28, proof", "2^(1/128) <= 1.0055", a ** 128 >= 2, f"1.0055^128 = {float(a ** 128):.5f}")
check("Lemma 6.28, proof", "2^(7/128) <= 1.039", b ** 128 >= 2 ** 7, f"1.039^128 = {float(b ** 128):.3f}")
total = 4 + 2 + 2 * a + F(79, 2) * (2 * b + 4)
check("Lemma 6.28, proof", "4 + 2 + 2^(1+1/128) + 39.5(2^(1+7/128) + 4) < 249", total < 249,
      f"at most {float(total):.4f}")
check("Lemma 6.28, proof", "a node at round k costs at most 8 M^(-gamma_k)|S| (6 for constants and multipliers, 2 for tables)",
      6 + 2 == 8)
check("Lemma 6.28, proof", "round nu < k contributes 2(2(k-nu+1) + 249) A_M t_0 2^k F_M^(nu-1) M^(2-gamma) and round k "
      "16 A_M t_0 2^k F_M^(k-1) M^(2-gamma), from n_nu^cell <= 2 t_0 2^k F_M^(nu-1) M^(2+gamma(3^(nu-1)-1))",
      2 * 8 == 16 and all(-(3 ** (nu - 1)) + (3 ** (nu - 1) - 1) == -1 for nu in range(1, 80)),
      "M-exponent: 2 - 3^(nu-1) gamma + gamma(3^(nu-1) - 1) = 2 - gamma")

# The bracket: sum_{nu<k} (2(k-nu+1) + 249) + 8 = k^2 + k - 2 + 249(k-1) + 8 = k^2 + 250k - 243,
# and K_k = 2 * bracket = 2k^2 + 500k - 486.
ok = True
for k in range(1, 3001):
    br = sum(2 * (k - nu + 1) + 249 for nu in range(1, k)) + 8
    ok &= br == k * k + k - 2 + 249 * (k - 1) + 8 == k * k + 250 * k - 243
    ok &= 2 * br == 2 * k * k + 500 * k - 486
check("Lemma 6.28, proof", "the bracket is k^2 + k - 2 + 249(k-1) + 8 = k^2 + 250k - 243, so K_k = 2k^2 + 500k - 486",
      ok, "k = 1..3000; both sides are polynomials of degree 2, equal at more than 3 points")
Kk = [F(-486), F(500), F(2)]
check("Lemma 6.28", "K_k <= 2k(k+250)", nonneg_from(padd([F(0), F(500), F(2)], pscale(-1, Kk)), 0),
      "2k(k+250) - K_k = 486")
check("Lemma 6.28, proof", "K_k - 2k = 2k^2 + 498k - 486 > 0 for k >= 1",
      padd(Kk, [F(0), F(-2)]) == [F(-486), F(498), F(2)] and nonneg_from(padd(Kk, [F(-1), F(-2)]), 1),
      "K_1 - 2 = 14")

finish()
