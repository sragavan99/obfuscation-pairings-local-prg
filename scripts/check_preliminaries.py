"""Checks the computed numbers of Sections 3 and 4 of the paper: the loss lev(n) of Theorem 3.11
and the steps of its proof, the counts and probabilities of Remarks 3.14 and 3.15, Lemma 3.16,
Lemmas 3.18 and 3.19, the ciphertext size of Section 3.5, the drawing of field elements and the
statistical term of Lemma 3.23, and the constants of Lemma 4.6 (with Definition 3.17).

All arithmetic is exact (integers and fractions). Logarithms enter only through comparisons of
integer powers or through rational bounds on ln 2 from its series.
"""
import itertools
import math
import random
from fractions import Fraction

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


# ---------------------------------------------------------------------------
# Exact polynomials in named variables, for identities (compare coefficients) and for
# inequalities p(x) >= 0 on x_i >= a_i (expand p(a + s) and check that every coefficient is >= 0).

class Poly:
    def __init__(self, terms=None):
        self.t = {k: Fraction(v) for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def var(name):
        return Poly({((name, 1),): 1})

    @staticmethod
    def _c(o):
        return o if isinstance(o, Poly) else Poly({(): o})

    def __add__(self, o):
        o = Poly._c(o)
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t.get(k, 0) + v
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-Poly._c(o))

    def __rsub__(self, o):
        return Poly._c(o) - self

    def __mul__(self, o):
        o = Poly._c(o)
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                d = dict(k1)
                for n, e in k2:
                    d[n] = d.get(n, 0) + e
                k = tuple(sorted(d.items()))
                t[k] = t.get(k, 0) + v1 * v2
        return Poly(t)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly({(): 1})
        for _ in range(n):
            r = r * self
        return r


def poly_identity(f, g, names):
    """f, g: functions of Poly variables; True if f == g as polynomials."""
    xs = [Poly.var(n) for n in names]
    return (f(*xs) - g(*xs)).t == {}


def poly_nonneg(f, lows):
    """f: function of Poly variables; lows: list of lower bounds. True if every coefficient of
    f(low + s) in the shifted variables s is >= 0, which proves f >= 0 on the box x_i >= low_i."""
    xs = [Poly.var("s%d" % i) + Fraction(a) for i, a in enumerate(lows)]
    return all(v >= 0 for v in f(*xs).t.values())


def ln2_bounds(terms=40):
    """Rational bounds lo < ln 2 < hi from ln 2 = sum_{k>=1} 1/(k 2^k)."""
    lo = sum(Fraction(1, k * 2 ** k) for k in range(1, terms + 1))
    hi = lo + Fraction(1, (terms + 1) * 2 ** terms)
    return lo, hi


def ceil_log2(n):
    """ceil(log2 n) for an integer n >= 1."""
    return (n - 1).bit_length()


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


# ===========================================================================
# Theorem 3.11: lev(n) = sum_{j=1}^{n-1} 2^{j(n+1) - j(j-1)/2}.

T311 = "Theorem 3.11"
P311 = "proof of Theorem 3.11"


def lev(n):
    return sum(2 ** (j * (n + 1) - j * (j - 1) // 2) for j in range(1, n))


def prod_pow(i, n):
    """prod_{l=i+1}^{n} 2^{l+1}, as an integer."""
    return 2 ** sum(l + 1 for l in range(i + 1, n + 1))


def A_closed(n):
    return sum(2 ** i * prod_pow(i, n) for i in range(2, n + 1))


def B_closed(n):
    return sum(2 * prod_pow(i, n) for i in range(2, n + 1))


NMAX = 200
check(T311, "lev(0) = lev(1) = 0", lev(0) == 0 and lev(1) == 0)

# Unrolling eps_i <= 2^{i+1} eps_{i-1} + 2^i eps_PP + 2 eps_Sym from eps_1 = 0 gives
# eps_n <= a_n eps_PP + b_n eps_Sym; the displayed A_n, B_n must equal a_n, b_n.
ok = True
a = b = 0
for n in range(2, NMAX + 1):
    a = 2 ** (n + 1) * a + 2 ** n
    b = 2 ** (n + 1) * b + 2
    ok = ok and a == A_closed(n) and b == B_closed(n)
check(P311, f"the recursion with eps_1 = 0 unrolls to the displayed A_n and B_n (n = 2..{NMAX}, exact)", ok)

ok = all(lev(n) == sum(2 ** (i + 1) * prod_pow(i, n) for i in range(2, n + 1)) for n in range(1, NMAX + 1))
check(P311, f"reindexing j = n+1-i: lev(n) = sum_{{i=2}}^n 2^(i+1) prod_{{l=i+1}}^n 2^(l+1) (n = 1..{NMAX})", ok)
ok = all(2 * A_closed(n) == lev(n) and B_closed(n) <= lev(n) for n in range(1, NMAX + 1))
check(P311, f"2 A_n = lev(n) and B_n <= lev(n) (n = 1..{NMAX})", ok)

# Exponent f(j) = j(n+1) - j(j-1)/2; f(j+1) - f(j) = n + 1 - j > 0 for j <= n - 1.
check(P311, "the exponent j(n+1) - j(j-1)/2 increases with j <= n-1: its step is n+1-j (identity)",
      poly_identity(lambda n, j: ((j + 1) * (n + 1) - (j + 1) * j * Fraction(1, 2)) - (j * (n + 1) - j * (j - 1) * Fraction(1, 2)),
                    lambda n, j: n + 1 - j, ["n", "j"]))
check(P311, "e_n = (n-1)(n+4)/2 = (n+1)(n+2)/2 - 3, and e_n is the exponent at j = n-1 (identities)",
      poly_identity(lambda n: (n - 1) * (n + 4) * Fraction(1, 2), lambda n: (n + 1) * (n + 2) * Fraction(1, 2) - 3, ["n"])
      and poly_identity(lambda n: (n - 1) * (n + 1) - (n - 1) * (n - 2) * Fraction(1, 2),
                        lambda n: (n - 1) * (n + 4) * Fraction(1, 2), ["n"]))
check(P311, "n^2 - e_n = (n^2 - 3n + 4)/2 (identity)",
      poly_identity(lambda n: n * n - (n - 1) * (n + 4) * Fraction(1, 2), lambda n: (n * n - 3 * n + 4) * Fraction(1, 2), ["n"]))
check(P311, "n - 2 <= (n^2 - 3n + 4)/2 is n^2 - 5n + 8 >= 0 (identity of the difference)",
      poly_identity(lambda n: (n * n - 3 * n + 4) * Fraction(1, 2) - (n - 2), lambda n: (n * n - 5 * n + 8) * Fraction(1, 2), ["n"]))
check(P311, "n^2 - 5n + 8 > 0 for every real n (discriminant 25 - 32 < 0)", 5 * 5 - 4 * 8 < 0, 25 - 32)
check(P311, "log(n-1) <= n-2, i.e. n-1 <= 2^(n-2), for n = 2..5000 (and n <= 2(n-1) gives the step n -> n+1)",
      all(n - 1 <= 2 ** (n - 2) for n in range(2, 5001)))
ok = all(lev(n) <= (n - 1) * 2 ** ((n + 1) * (n + 2) // 2 - 3) <= 2 ** (n * n) for n in range(1, NMAX + 1))
check(T311, f"lev(n) <= (n-1) 2^((n+1)(n+2)/2-3) <= 2^(n^2) (n = 1..{NMAX}, exact), and lev(0) = 0 <= 2^0", ok and lev(0) <= 1,
      "lev(2..5) = " + ", ".join(str(lev(n)) for n in range(2, 6)))

# ===========================================================================
# Remark 3.14: at most 2^{N_T+1} - 1 strings of at most N_T bits.

check("Remark 3.14", "the bit strings of length at most N_T number 2^(N_T+1) - 1 (N_T = 0..40)",
      all(sum(2 ** i for i in range(NT + 1)) == 2 ** (NT + 1) - 1 for NT in range(41)))
check("Remark 3.14", "j_p >= 6 gives 1/j_p <= 1/6 < 1/3", Fraction(1, 6) < Fraction(1, 3))

# ===========================================================================
# Remark 3.15: exception probabilities, by exhaustive enumeration over F_p, p = 2, 3, 5, 7.
# Instance (M, z) with M in F_p^{3x2}. Real side: z = M w; exception: rank M < 2.
# Random side: exception: (M | z) singular.

R315 = "Remark 3.15"


def rank_lt2_3x2(rows, p):
    (a, b), (c, d), (e, f) = rows
    return (a * d - b * c) % p == 0 and (a * f - b * e) % p == 0 and (c * f - d * e) % p == 0


def det3(m, p):
    (a, b, c), (d, e, f), (g, h, i) = m
    return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % p


ok_bd_real = ok_bd_rand = ok_d_real = ok_d_rand = ok_d_det = ok_3_real = ok_3_rand = True
for p in (2, 3, 5, 7):
    q = Fraction(1, p)
    F = range(p)
    # bilateral DLIN: rows (x,0), (0,y), (1,1); random side z uniform in F_p^3.
    cnt = sum(rank_lt2_3x2(((x, 0), (0, y), (1, 1)), p) for x in F for y in F)
    ok_bd_real &= Fraction(cnt, p ** 2) <= q ** 2
    cnt = sum(det3(((x, 0, z1), (0, y, z2), (1, 1, z3)), p) == 0
              for x in F for y in F for z1 in F for z2 in F for z3 in F)
    pr = Fraction(cnt, p ** 5)
    ok_bd_rand &= pr <= q + q ** 2 and pr == q + q ** 2 - q ** 3
    # DLIN in the form (x, y, x r1, y r2, r1 + r2 or zeta): same M; z = (x r1, y r2, zeta).
    cnt = sum(rank_lt2_3x2(((x, 0), (0, y), (1, 1)), p) for x in F for y in F)
    ok_d_real &= Fraction(cnt, p ** 2) <= q ** 2
    cnt = 0
    for x, y, r1, r2, ze in itertools.product(F, repeat=5):
        d = det3(((x, 0, x * r1), (0, y, y * r2), (1, 1, ze)), p)
        ok_d_det &= d == (x * y * (ze - r1 - r2)) % p
        cnt += d == 0
    ok_d_rand &= Fraction(cnt, p ** 5) <= 3 * q
    # Three random bases g^x, g^y, g^w: rows (x,0), (0,y), (w,w); random side: last element uniform.
    cnt = sum(rank_lt2_3x2(((x, 0), (0, y), (w, w)), p) for x in F for y in F for w in F)
    ok_3_real &= Fraction(cnt, p ** 3) == Fraction(3 * p - 2, p ** 3)
    if p <= 5:
        cnt = sum(det3(((x, 0, x * r1), (0, y, y * r2), (w, w, ze)), p) == 0
                  for x, y, w, r1, r2, ze in itertools.product(F, repeat=6))
        ok_3_rand &= Fraction(cnt, p ** 6) <= 3 * q
check(R315, "bilateral DLIN: P[rank M < 2] = 1/p^2 (exhaustive, p = 2, 3, 5, 7)", ok_bd_real)
check(R315, "bilateral DLIN: P[(M|z) singular] = 1/p + 1/p^2 - 1/p^3 <= 1/p + 1/p^2 (exhaustive, p = 2..7)", ok_bd_rand)
check(R315, "DLIN, form of the remark: det(M|z) = xy(zeta - r1 - r2) (all points, p = 2..7)", ok_d_det)
check(R315, "DLIN, form of the remark: exceptions at most 1/p^2 and 3/p (exhaustive, p = 2..7)", ok_d_real and ok_d_rand)
check(R315, "three random bases: P[rank M < 2] = (3p-2)/p^3 (exhaustive, p = 2..7)", ok_3_real)
check(R315, "three random bases, last element uniform: P[(M|z) singular] <= 3/p (exhaustive, p = 2, 3, 5)", ok_3_rand)
# Closed forms for all primes below 3000: 1 - (1-1/p)^3 <= 3/p, and (3p-2)/p^3 <= 1/p.
ok = all(1 - (1 - Fraction(1, p)) ** 3 <= Fraction(3, p) for p in primes_upto(3000))
check(R315, "1 - (1 - 1/p)^3 <= 3/p for every prime p < 3000", ok)

# Drawing the 9 entries of L as integers of 2 ceil(C_p kappa) + 10 bits: each is within
# p / 2^(2 ceil(C_p kappa) + 10) <= 1/(1024 p) of uniform (as p <= 2^ceil(C_p kappa)), and
# 9 entries on each of the two sides give at most 18/(1024 p) <= 1/(32 p).
check(R315, "9 entries on each side, each within 1/(1024p): 18/1024 <= 1/32", Fraction(18, 1024) <= Fraction(1, 32))
ok = True
for c in range(1, 12):
    for p in primes_upto(2 ** c):
        bits = 2 * c + 10
        r = 2 ** bits % p
        tv = Fraction(r * (p - r), p * 2 ** bits)
        ok &= tv <= Fraction(1, 1024 * p)
check(R315, "one entry of 2c+10 bits mod p, p <= 2^c, is within 1/(1024p) of uniform (all p <= 2^c, c <= 11)", ok)
# Losses: sum of the two exception bounds plus 1/(32p).
ok_bd = ok_d = ok_3 = True
for p in primes_upto(5000):
    q = Fraction(1, p)
    if p >= 3:
        ok_bd &= q ** 2 + (q + q ** 2) + q / 32 <= 2 * q
        ok_3 &= Fraction(3 * p - 2, p ** 3) + 3 * q + q / 32 <= 4 * q
    ok_d &= q ** 2 + 3 * q + q / 32 <= 4 * q
check(R315, "losses at most 2/p (bilateral DLIN) and 4/p (DLIN, both forms) for primes 3 <= p < 5000 "
      "(at p = 2 the bounds are at least 1)", ok_bd and ok_d and ok_3)
check(R315, "the bilateral DLIN loss bound holds for every p >= 3: (1/p)(31/32 - 2/p) >= 0 iff p >= 64/31",
      Fraction(64, 31) <= 3)

# ===========================================================================
# Lemma 3.16.

L316 = "proof of Lemma 3.16"
ok2 = ok3 = True
for p in (2, 3, 5):
    q = Fraction(1, p)
    F = range(p)
    cnt = 0
    for row1 in itertools.product(F, repeat=3):
        for row2 in itertools.product(F, repeat=3):
            minors = [(row1[i] * row2[j] - row1[j] * row2[i]) % p for i, j in ((0, 1), (0, 2), (1, 2))]
            cnt += all(m == 0 for m in minors)
    pr = Fraction(cnt, p ** 6)
    ok2 &= pr == q ** 3 + q ** 2 - q ** 5 and pr <= q ** 3 + q ** 2
    if p <= 3:
        cnt = sum(det3(m, p) == 0 for m in itertools.product(itertools.product(F, repeat=3), repeat=3))
        pr = Fraction(cnt, p ** 9)
        ok3 &= pr == 1 - (1 - q) * (1 - q ** 2) * (1 - q ** 3) and pr <= q + q ** 2 + q ** 3
check(L316, "a uniform 2x3 matrix has rank < 2 with probability p^-3 + p^-2 - p^-5 <= p^-3 + p^-2 (exhaustive, p = 2, 3, 5)", ok2)
check(L316, "a uniform 3x3 matrix is singular with probability 1 - (1-1/p)(1-1/p^2)(1-1/p^3) <= p^-1 + p^-2 + p^-3 (exhaustive, p = 2, 3)", ok3)
ok = all(1 - (1 - Fraction(1, p)) * (1 - Fraction(1, p ** 2)) * (1 - Fraction(1, p ** 3))
         <= Fraction(1, p) + Fraction(1, p ** 2) + Fraction(1, p ** 3) < Fraction(1, p - 1) for p in primes_upto(3000))
check(L316, "both bounds are at most 1/(p-1) (the geometric series sum_{i>=1} p^-i = 1/(p-1)); primes p < 3000", ok)
check(L316, "F' draws 3w field elements and uses 9w exponentiations per source group: (2+1) w entries, 3 powers each",
      all(3 * (2 * w + w) == 9 * w for w in range(1, 100)))

# ===========================================================================
# Lemmas 3.18 and 3.19.

ok = True
for s in range(0, 301):
    M = 2 ** s
    c = ceil_log2(2 * M + 2)
    ok &= 2 ** (2 * c) >= (2 * M + 2) ** 2 > 4 * M
check("proof of Lemma 3.18", "2^(2W) >= (2M+2)^2 > 4M when W >= ceil(log(2M+2)) (M = 2^0..2^300)", ok)

ok = True
for p in primes_upto(127):
    for ell in range(1, 14):
        counts = [0] * p
        for v in range(2 ** ell):
            counts[v % p] += 1
        tv = sum(abs(Fraction(cn, 2 ** ell) - Fraction(1, p)) for cn in counts) / 2
        r = 2 ** ell % p
        ok &= tv == Fraction(r * (p - r), p * 2 ** ell) and tv <= Fraction(p, 2 ** ell)
check("proof of Lemma 3.19", "an l-bit uniform integer mod p is at distance r(p-r)/(p 2^l) <= p/2^l from uniform, "
      "r = 2^l mod p (primes p < 128, l = 1..13, exact)", ok)

# ===========================================================================
# Section 3.5 and Lemma 3.23.

check("Section 3.5, after Definition 3.20", "the ciphertext has 3n_1 + 3n_2 + 3 group elements: 3 + n_1 + (2n_2 + 2n_1) + n_2",
      poly_identity(lambda n1, n2: 3 + n1 + (2 * n2 + 2 * n1) + n2, lambda n1, n2: 3 * n1 + 3 * n2 + 3, ["n1", "n2"]))

ok_gap = ok_floor = True
for ell in range(1, 6):
    fr = sorted({Fraction(i, pp) for pp in range(1, 2 ** ell + 1) for i in range(pp)})
    gaps = [y - x for x, y in zip(fr, fr[1:])] + [1 - fr[-1]]
    ok_gap &= min(gaps) >= Fraction(1, 2 ** (2 * ell))
    for v in fr:
        k = math.ceil(2 ** (2 * ell) * v)
        ok_floor &= k < 2 ** (2 * ell)
        for p in primes_upto(2 ** ell):
            # floor(U p) is constant on [v, next fraction), as every j/p is in the set; it equals floor(v p).
            ok_floor &= (k * p) // 2 ** (2 * ell) == math.floor(v * p)
check("proof of Lemma 3.23", "distinct fractions i/p' with 0 <= i < p' <= 2^l differ by at least 2^(-2l) (l = 1..5, exhaustive)", ok_gap)
check("proof of Lemma 3.23", "k = ceil(2^(2l) v) < 2^(2l) and floor(k p / 2^(2l)) = floor(U p) for every prime p <= 2^l (l = 1..5, exhaustive)", ok_floor)
check("Lemma 3.23", "statistical term 5/(p_min - 1): 1 (abort, V_2) + 2 (V_4) + 2 (V_5) = 5", 1 + 2 + 2 == 5, 1 + 2 + 2)

# ===========================================================================
# Section 4: the exponent A of Definition 3.17 and Lemma 4.6.

L46 = "Lemma 4.6"
P46 = "proof of Lemma 4.6"
ok = True
for den in range(1, 40):
    for num in range(1, 80):
        tau = Fraction(num, den)
        b = math.floor(1 / tau) + 2
        for jbar in (2, 3, 4, 7):
            ok &= b * tau > 1 and 4 * jbar * b * tau > 8
check("Section 4.1, before Lemma 4.6", "b = floor(1/tau) + 2 > 1/tau, so A tau = 4 jbar b tau > 8 for jbar >= 2 "
      "(tau = num/den, num < 80, den < 40)", ok)

check(P46, "m + 2 <= 2 r^A for r >= 2, A >= 1 (r = 2..200, A = 1..12)",
      all(r ** A + 2 <= 2 * r ** A for r in range(2, 201) for A in range(1, 13)))
# ceil(log(m+2)) <= 2 + A log r  <=>  2^(ceil(log(m+2)) - 2) <= r^A  (exact integers).
check(P46, "ceil(log(m+2)) <= 2 + A log r for m = r^A (r = 2..300, A = 1..12, exact)",
      all(2 ** (ceil_log2(r ** A + 2) - 2) <= r ** A for r in range(2, 301) for A in range(1, 13)))
check(P46, "2 + A x <= (A+3)(1+x) for A, x >= 0: the difference is A + 1 + 3x",
      poly_identity(lambda A, x: (A + 3) * (1 + x) - (2 + A * x), lambda A, x: A + 1 + 3 * x, ["A", "x"]))
check(P46, "3 + 2 e_0 > 1.45 e_0 for e_0 >= 1 (the difference minus 3 is 0.55 e_0 >= 0)",
      poly_nonneg(lambda e: (3 + 2 * e - Fraction(145, 100) * e) - 3, [1]))
lo, hi = ln2_bounds()
check(P46, "1.45 > 1/ln 2, so 1.45 e_0 > e_0/ln 2 for e_0 >= 1 (rational lower bound on ln 2 from its series)",
      Fraction(145, 100) * lo > 1, f"1/ln 2 < {float(1 / lo):.6f}")


def capacity_Y0(A, e0):
    y = max(5, 2 + 2 * e0)
    while (A + 3) ** e0 * (1 + y) ** e0 > 2 ** y:
        y += 1
    return y


def q_of(m, e0):
    return m * ceil_log2(m + 2) ** e0


ok = True
cases = [(5, 1, Fraction(1, 2)), (9, 2, Fraction(1, 4)), (3, 1, Fraction(1)), (13, 3, Fraction(1, 6)), (7, 4, Fraction(1, 3))]
detail = []
for A, e0, tau in cases:
    assert A * tau > 2
    y0 = capacity_Y0(A, e0)
    Y0 = 2 ** y0
    detail.append(f"A={A},e0={e0}: Y0=2^{y0}")
    rs = list(range(Y0, Y0 + 200)) + [Y0 * 3 + 1, Y0 ** 2, 2 ** (2 * y0 + 7) - 1]
    for r in rs:
        m = r ** A
        ok &= ceil_log2(m + 2) ** e0 <= r
        lhs = r * q_of(m, e0)
        # r q(m) <= floor(m^(1+tau))  <=>  (r q(m))^den <= m^(den + num), as r q(m) is an integer.
        ok &= lhs ** tau.denominator <= m ** (tau.denominator + tau.numerator)
check(L46, "with Y_0 as defined, ceil(log(m+2))^e_0 <= r and r q(m) <= floor(m^(1+tau)) at m = r^A "
      "(spot check: 5 settings of (A, e_0, tau), about 200 values of r each, exact)", ok, "; ".join(detail))

finish()
