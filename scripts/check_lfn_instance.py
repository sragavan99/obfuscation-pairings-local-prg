"""Checks the computed numbers of Section 12 of the paper: the counts of Lemma 12.2, the
probabilities of Remark 12.7, the constants of the construction of Section 12.2 and of
Lemmas 12.8 to 12.13, the onset of Corollary 12.14, the constants of Corollary 12.15,
Lemma 12.16 and Corollary 12.17, and the arity and stretch quoted in Remark 12.18.

Arithmetic is exact (integers and fractions) wherever a claim is decided. The exponential
function enters through rational bounds on e and on ln 2 from their series, and, for a few
spot checks of elementary inequalities, through the decimal module at a stated precision.
"""
import itertools
import math
import random
from decimal import Decimal, getcontext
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


def e_bounds(terms=25):
    """Rational bounds lo < e < hi from e = sum_k 1/k!, with tail at most 2/(terms+1)!."""
    lo = sum(Fraction(1, math.factorial(k)) for k in range(terms + 1))
    return lo, lo + Fraction(2, math.factorial(terms + 1))


def ceil_log2(n):
    """ceil(log2 n) for an integer n >= 1."""
    return (n - 1).bit_length()


def log2_3_lower(num, den):
    """True if num/den < log2 3, i.e. 2^num < 3^den."""
    return 2 ** num < 3 ** den


random.seed(20261220)
getcontext().prec = 80
E_LO, E_HI = e_bounds()
LN2_LO, LN2_HI = ln2_bounds()

# ===========================================================================
# Lemma 12.2 (canonical description).

ok = all(sum(math.comb(N, v) for v in range(d + 1)) <= (N + 1) ** d for N in range(1, 81) for d in range(1, 11))
check("proof of Lemma 12.2", "sum_{v<=d'} C(N,v) <= (N+1)^d' (N = 1..80, d' = 1..10)", ok)


def canonical(f, N, d):
    """The algorithm of the proof; returns (relevant coordinates, table, number of evaluations)."""
    evals = 0
    rel = []
    for j in range(N):
        found = False
        for v in range(d + 1):
            for S in itertools.combinations(range(N), v):
                y = [1 if i in S else 0 for i in range(N)]
                y2 = list(y)
                y2[j] ^= 1
                evals += 2
                if f(y) != f(y2):
                    found = True
                    break
            if found:
                break
        if found:
            rel.append(j)
    table = {}
    for xs in itertools.product((0, 1), repeat=len(rel)):
        y = [0] * N
        for l, a in enumerate(rel):
            y[a] = xs[l]
        evals += 1
        table[xs] = f(y)
    return rel, table, evals


ok = True
worst = 0
for trial in range(300):
    N = random.randint(1, 7)
    d = random.randint(1, 3)
    S = random.sample(range(N), min(d, N))
    tab = {xs: random.randint(0, 1) for xs in itertools.product((0, 1), repeat=len(S))}
    f = (lambda S, tab: (lambda y: tab[tuple(y[a] for a in S)]))(S, tab)
    rel, table, evals = canonical(f, N, d)
    ok &= len(rel) <= d and set(rel) <= set(S)
    for y in itertools.product((0, 1), repeat=N):
        ok &= f(list(y)) == table[tuple(y[a] for a in rel)]
    bound = 2 * N * (N + 1) ** d + 2 ** d
    ok &= evals <= bound
    worst = max(worst, Fraction(evals, bound))
check("Lemma 12.2", "the algorithm recovers f and uses at most 2N(N+1)^d' + 2^d' evaluations "
      "(300 random d'-juntas, N <= 7, d' <= 3, every input)", ok, f"largest ratio to the bound {float(worst):.3f}")

check("proof of Lemma 12.3", "exp(-x) <= 2^-x for x >= 0, as e > 2", E_LO > 2)

# ===========================================================================
# Remark 12.7.

R127 = "Remark 12.7"
ok = True
for N in range(2, 11):
    for d in range(1, 4):
        if d > N:
            continue
        S = math.perm(N, d)
        prod = Fraction(1)
        for K in range(2, min(S + 1, 200) + 1):
            prod *= 1 - Fraction(K - 1, S)
            p_coinc = 1 - prod
            x = Fraction(K * (K - 1), 2 * N ** d)
            # 1 - exp(-x) via decimal, 80 digits; the margins below are far above 10^-70.
            one_minus_exp = 1 - (-Decimal(x.numerator) / Decimal(x.denominator)).exp()
            dec = Decimal(p_coinc.numerator) / Decimal(p_coinc.denominator)
            ok &= dec >= one_minus_exp - Decimal(10) ** -70
            ok &= one_minus_exp >= min(Decimal(1) / 2, Decimal(x.numerator) / Decimal(2 * x.denominator)) - Decimal(10) ** -70
            ok &= p_coinc >= min(Fraction(1, 2), Fraction(K * (K - 1), 4 * N ** d))
check(R127, "two of K hyperedges coincide with probability >= 1 - exp(-K(K-1)/(2N^d')) >= min(1/2, K(K-1)/(4N^d')) "
      "(N <= 10, d' <= 3, K <= 200; exact for the outer inequality)", ok)
check(R127, "e^-1 < 1/2 (e > 2), used for x >= 1 in 1 - e^-x >= min(1/2, x/2)", E_LO > 2)
check(R127, "on the real side y_i + y_j = e_i + e_j is 0 with probability eta^2 + (1-eta)^2 = (1 + (1-2 eta)^2)/2, "
      "so the gap is (1-2 eta)^2/2 (identities)",
      poly_identity(lambda h: h * h + (1 - h) * (1 - h), lambda h: (1 + (1 - 2 * h) ** 2) * Fraction(1, 2), ["h"])
      and poly_identity(lambda h: (1 + (1 - 2 * h) ** 2) * Fraction(1, 2) - Fraction(1, 2), lambda h: (1 - 2 * h) ** 2 * Fraction(1, 2), ["h"]))
ok = True
for d in range(1, 5):
    for tab in itertools.product((0, 1), repeat=2 ** d):
        bias = Fraction(sum(tab), 2 ** d) - Fraction(1, 2)
        ok &= (bias * 2 ** d).denominator == 1 and (bias == 0 or abs(bias) >= Fraction(1, 2 ** d))
check(R127, "the bias Pr[P = 1] - 1/2 is a multiple of 2^-d', so 0 or at least 2^-d' (every predicate, d' <= 4)", ok)
check(R127, "the expected shift per output: eta + p(1 - 2 eta) - 1/2 = (1 - 2 eta)(p - 1/2) (identity)",
      poly_identity(lambda h, p: h + p * (1 - 2 * h) - Fraction(1, 2), lambda h, p: (1 - 2 * h) * (p - Fraction(1, 2)), ["h", "p"]))
ok = True
for N in range(1, 151):
    for d in range(1, min(N, 8) + 1):
        p_int = 1 - Fraction(math.comb(N - d, d), math.comb(N, d))
        ok &= p_int <= Fraction(d * d, N)
check(R127, "an ordered pair of hyperedges intersects with probability 1 - C(N-d',d')/C(N,d') <= d'^2/N (N <= 150, d' <= 8)", ok)
ok = True
for _ in range(300):
    K = Fraction(random.randint(1, 10 ** 6))
    d = Fraction(random.randint(1, 20))
    D = 2 ** int(d)
    mu = Fraction(random.randint(1, 1000), 1000)
    N = Fraction(random.randint(1, 10 ** 6))
    eta = Fraction(random.randint(0, 499), 1000)
    var = K / 4 + K * K * d * d / (4 * mu * N)
    half_shift = K * (1 - 2 * eta) / (2 * D)
    ok &= var / half_shift ** 2 == (1 / K + d * d / (mu * N)) * D * D / (1 - 2 * eta) ** 2
check(R127, "Chebyshev with variance at most (K + I)/4, E[I] <= K^2 d'^2/(mu_0 N), and threshold at half the shift "
      "K(1-2 eta)2^-d'/2 gives exactly (1/K + d'^2/(mu_0 N)) 2^(2d')/(1-2 eta)^2 (300 random rational points)", ok)

# ===========================================================================
# Section 12.2: the construction.

C122 = "Section 12.2, Construction"
ok = True
for _ in range(5000):
    beta = Fraction(random.randint(1, 9999), 10000)
    rho = Fraction(random.randint(1, 30000), 10000)
    A = max(math.ceil(13 / beta), math.ceil(2 / rho))
    ok &= A * beta >= 13 and A * rho >= 2 and A >= 14
check(C122, "A_L >= max(ceil(13/beta), ceil(2/rho)) gives A_L beta >= 13, A_L rho >= 2 and, as beta < 1, A_L >= 14 "
      "(5000 random rational beta, rho; 13/beta > 13 forces ceil(13/beta) >= 14)", ok)


def r_of(m, A):
    """Largest r with (2^r)^(A+1) <= m."""
    return (m.bit_length() - 1) // (A + 1)


ok = True
for A in range(1, 31):
    T = 2 ** ((2 * A + 3) * (A + 1))
    for m in (T - 1, T, T + 1, 2 * T, 3 * T + 5, 2 ** ((2 * A + 3) * (A + 1) + A) - 1):
        ok &= (r_of(m, A) >= 2 * A + 3) == (m >= T)
check(C122, "m is active (r >= 2A_L + 3) exactly when m >= 2^((2A_L+3)(A_L+1)) (A_L = 1..30, values around the threshold)", ok)
check(C122, "z^(A_L-2) bins of z^4 outputs cover the Z = z^(A_L+2) outputs (A_L = 2..60, z = 2^1..2^12)",
      all((2 ** r) ** (A - 2) * (2 ** r) ** 4 == (2 ** r) ** (A + 2) for A in range(2, 61) for r in range(1, 13)))
ok = True
for A in range(1, 31):
    for z in (2, 4, 8):
        for j in range(A + 1):
            ok &= (sum(Fraction(math.factorial(A), math.factorial(jj)) * z ** (8 * (A - jj)) for jj in range(j + 1))).denominator == 1
check(C122, "multiplying the sums of Psi_j by A_L! z^(8 A_L) gives integers (A_L <= 30, z = 2, 4, 8)", ok)
check(C122, "a bin uses 4 A_L r bits for V_b (z^(4A_L) = 2^(4 A_L r)) and 4 A_L r bits for its A_L cells (2 coordinates of 2r bits)",
      all((2 ** r) ** (4 * A) == 2 ** (4 * A * r) and A * 2 * (2 * r) == 4 * A * r for A in range(1, 40) for r in range(1, 40)))

# ===========================================================================
# Lemma 12.8.

L128 = "Lemma 12.8"
P128 = "proof of Lemma 12.8"


def samples(A):
    """Active seed lengths m for A_L = A: thresholds, interval ends and random values."""
    T = 2 ** ((2 * A + 3) * (A + 1))
    out = [T, T + 1, 2 * T - 1, 2 ** ((2 * A + 4) * (A + 1)) - 1, 2 ** ((2 * A + 4) * (A + 1))]
    for _ in range(20):
        out.append(random.randint(T, 2 ** ((2 * A + 9) * (A + 1))))
    return out


ok1 = ok2 = ok3 = ok4 = True
for A in (14, 15, 17, 20):
    for m in samples(A):
        r = r_of(m, A)
        z = 2 ** r
        N = z ** A
        Z = z ** (A + 2)
        assert r >= 2 * A + 3
        ok1 &= z ** (A + 1) <= m < (2 * z) ** (A + 1) and (2 ** A * N) ** (A + 1) > m ** A and m < 2 ** (A + 1) * N * N
        # floor(m^(1+tau)) <= Z with 1 + tau = (2A+3)/(2A+2):  m^(2A+3) < (Z+1)^(2A+2).
        ok2 &= m ** (2 * A + 3) < (Z + 1) ** (2 * A + 2)
        ok3 &= (1 + 2 * A) * N < z ** (A + 1) <= m
        ok4 &= N + 8 * A * r * z ** (A - 2) <= 2 * z ** A <= z ** (A + 1) <= m
check(L128, "(1) z^(A+1) <= m < (2z)^(A+1), N > m^(A/(A+1))/2^A and m < 2^(A+1) N^2 (A_L = 14, 15, 17, 20; 25 active m each, exact)", ok1)
check(L128, "(2) floor(m^(1+tau)) <= Z (same values, exact)", ok2)
check(L128, "(3) (1 + 2A_L)N < z^(A_L+1) <= m (same values)", ok3)
check(L128, "(4) N + 8 A_L r z^(A_L-2) <= 2 z^(A_L) <= z^(A_L+1) <= m (same values)", ok4)
check(P128, "(A_L+1)(1+tau) = A_L + 3/2 for tau = 1/(2(A_L+1)) (A_L = 1..500, exact)",
      all((A + 1) * (1 + Fraction(1, 2 * (A + 1))) == A + Fraction(3, 2) for A in range(1, 501)))
check(P128, "(r+1)(A_L+3/2) <= r(A_L+2) exactly when r >= 2A_L + 3 (A_L = 1..300, r = 1..4A_L+10)",
      all(((r + 1) * (A + Fraction(3, 2)) <= r * (A + 2)) == (r >= 2 * A + 3) for A in range(1, 301) for r in range(1, 4 * A + 11)))
ok = True
for _ in range(3000):
    rho = Fraction(random.randint(1, 30000), 10000)
    A = max(14, math.ceil(2 / rho)) + random.randint(0, 5)
    ok &= A + 2 <= A * (1 + rho)
check(P128, "Z = z^(A_L+2) <= z^(A_L(1+rho)) = N^(1+rho) when A_L rho >= 2 (exponents; 3000 random rational rho)", ok)
check(P128, "(3) N + 2A_L z^(A_L-2) z^2 = (1 + 2A_L) N (identity in N = z^(A_L))",
      all((2 ** r) ** A + 2 * A * (2 ** r) ** (A - 2) * (2 ** r) ** 2 == (1 + 2 * A) * (2 ** r) ** A for A in range(2, 40) for r in range(1, 20)))
check(P128, "(3) 1 + 2A_L < 2^(2A_L+3) (A_L = 0..2000)", all(1 + 2 * A < 2 ** (2 * A + 3) for A in range(2001)))
check(P128, "(4) A_L <= (r-3)/2 < r for r >= 2A_L + 3", all(Fraction(r - 3, 2) < r for r in range(3, 5000)))
check(P128, "(4) 8r^2 <= 4^r for r = 4..3000, and ((r+1)/r)^2 <= 4 for r >= 1 gives the step r -> r+1",
      all(8 * r * r <= 4 ** r for r in range(4, 3001)) and all((r + 1) ** 2 <= 4 * r * r for r in range(1, 3001)))
ok = True
for A in range(14, 61):
    for r in range(2 * A + 3, 2 * A + 41):
        z = 2 ** r
        ok &= 8 * A * r * z ** (A - 2) < z ** A
check(P128, "(4) 8 A_L r z^(A_L-2) < z^(A_L) (A_L = 14..60, r = 2A_L+3..2A_L+42, exact)", ok)
check(P128, "z^2 = 4^r >= 4^(2A_L+3) = 64 * 16^(A_L) (A_L = 0..500)", all(4 ** (2 * A + 3) == 64 * 16 ** A for A in range(501)))
check(P128, "16^(A_L) >= 1 + 15A_L (Bernoulli; A_L = 0..2000)", all(16 ** A >= 1 + 15 * A for A in range(2001)))
check(P128, "64(1 + 15A_L) >= 48A_L + 12 for A_L >= 0 (difference 912A_L + 52)",
      poly_nonneg(lambda A: 64 * (1 + 15 * A) - (48 * A + 12), [0]))
check(P128, "13 A_L r <= 13 r(r-3)/2, from A_L <= (r-3)/2", all(13 * A * r <= Fraction(13 * r * (r - 3), 2)
                                                               for A in range(14, 100) for r in range(2 * A + 3, 2 * A + 50)))
check(P128, "at r = 9 the bound 13 r(r-3)/2 <= 2^r reads 351 <= 512", 13 * 9 * 6 // 2 == 351 and 351 <= 2 ** 9 == 512,
      f"{13 * 9 * 6 // 2} <= {2 ** 9}")
check(P128, "the ratio step from r to r+1 holds when 2r(r-3) - (r+1)(r-2) = r^2 - 5r + 2 >= 0 (identity)",
      poly_identity(lambda r: 2 * r * (r - 3) - (r + 1) * (r - 2), lambda r: r * r - 5 * r + 2, ["r"]))
check(P128, "r^2 - 5r + 2 >= 0 for r >= 5 (shifted coefficients)", poly_nonneg(lambda r: r * r - 5 * r + 2, [5]))
check(P128, "13 r(r-3)/2 <= 2^r for r = 9..3000", all(13 * r * (r - 3) <= 2 * 2 ** r for r in range(9, 3001)))
check(P128, "r >= 2A_L + 3 >= 31, as A_L >= 14", 2 * 14 + 3 == 31, 2 * 14 + 3)

# ===========================================================================
# Lemma 12.9.

P129 = "proof of Lemma 12.9"
# Per bin and hit: comparison 4 * (4 A r); 2r negations per coordinate; per coordinate z^2 ANDs of 2r
# literals (2r - 1 gates each); 2 z^2 gates with the enabling bit.
check(P129, "gates per bin and hit: 4(4A_L r) + 2(2r) + 2 z^2 (2r-1) + 2z^2 = 16A_L r + 4r + 4r z^2 (identity)",
      poly_identity(lambda A, r, z: 4 * (4 * A * r) + 2 * (2 * r) + 2 * z * z * (2 * r - 1) + 2 * z * z,
                    lambda A, r, z: 16 * A * r + 4 * r + 4 * r * z * z, ["A", "r", "z"]))
check(P129, "3 n_gt = 12 A_L r z^(A_L) + A_L r(48A_L + 12) z^(A_L-2) (identity after dividing by z^(A_L-2))",
      poly_identity(lambda A, r, z: 3 * A * (16 * A * r + 4 * r + 4 * r * z * z),
                    lambda A, r, z: 12 * A * r * z * z + A * r * (48 * A + 12), ["A", "r", "z"]))
ok = True
for A in range(14, 61):
    for r in range(2 * A + 3, 2 * A + 41):
        z = 2 ** r
        g = z ** (A - 2) * A * (16 * A * r + 4 * r + 4 * r * z * z)
        ok &= 3 * g <= 13 * A * r * z ** A <= z ** (A + 1)
check(P129, "3 n_gt <= 13 A_L r z^(A_L) <= z^(A_L+1) (A_L = 14..60, r = 2A_L+3..2A_L+42, exact)", ok)
check(P129, "size at the heads: m + m + 2 + n_gt + (2 n_gt + m) = 3m + 2 + 3 n_gt, and (4m + 2) minus it is m - 3 n_gt >= 0",
      poly_identity(lambda m, g: m + m + 2 + g + (2 * g + m), lambda m, g: 3 * m + 2 + 3 * g, ["m", "g"])
      and poly_identity(lambda m, g: (4 * m + 2) - (3 * m + 2 + 3 * g), lambda m, g: m - 3 * g, ["m", "g"]))
check(P129, "counting both ends adds at most 2 n_gt + m: 4m + 2 + 5 n_gt <= (17/3) m + 2 when 3 n_gt <= m (4 + 5/3 = 17/3)",
      4 + Fraction(5, 3) == Fraction(17, 3))
check(P129, "(log 3)^4 > 6: log2 3 > 1.57 (2^157 < 3^100) and 1.57^4 > 6",
      log2_3_lower(157, 100) and Fraction(157, 100) ** 4 > 6, f"1.57^4 = {float(Fraction(157, 100) ** 4):.4f}")
check(P129, "(17/3) m + 2 <= 6m exactly when m >= 6, and 4m + 2 <= 6m for m >= 1",
      all((Fraction(17, 3) * m + 2 <= 6 * m) == (m >= 6) for m in range(1, 1000)) and all(4 * m + 2 <= 6 * m for m in range(1, 1000)))
check(P129, "active m >= 2^((2*14+3)(14+1)) >= 6", 2 ** (31 * 15) >= 6)

# ===========================================================================
# Lemma 12.10 (Fourier transforms on {0,1}^n).

L1210 = "proof of Lemma 12.10"
ok = True
for n in range(1, 9):
    for t in itertools.product((0, 1), repeat=n):
        val = Fraction(sum((-1) ** t[i] for i in range(n)), n)
        ok &= val == 1 - Fraction(2 * sum(t), n)
check(L1210, "the transform of Unit is 1 - 2|t|/n (n = 1..8, every t)", ok)
ok = True
for n in range(1, 6):
    for p in (Fraction(1, 3), Fraction(1, 7), Fraction(2, 5)):
        for t in itertools.product((0, 1), repeat=n):
            s = Fraction(0)
            for w in itertools.product((0, 1), repeat=n):
                pr = Fraction(1)
                for wi in w:
                    pr *= p if wi else 1 - p
                s += pr * (-1) ** sum(a * b for a, b in zip(t, w))
            ok &= s == (1 - 2 * p) ** sum(t)
check(L1210, "the transform of Bern(p)^(x n) is (1 - 2p)^|t| (n = 1..5, three values of p, every t)", ok)
check(L1210, "-v + v(1 - 2|t|/n) = -2v|t|/n (exponent of the transform of Po_v; identity)",
      poly_identity(lambda v, w: -v + v * (1 - 2 * w), lambda v, w: -2 * v * w, ["v", "w"]))

# ===========================================================================
# Lemma 12.11.

L1211 = "Lemma 12.11"
P1211 = "proof of Lemma 12.11"
check(L1211, "e^(1/2) < 2, i.e. e < 4 (rational upper bound on e)", E_HI < 4, f"e < {float(E_HI):.12f}")


def bin_law(A, z):
    """Exact Psi_j, nu_j and the rounding errors phi_j for one bin."""
    w = [Fraction(1, math.factorial(j) * z ** (8 * j)) for j in range(A + 1)]
    tot = sum(w)
    Psi = [sum(w[: j + 1]) / tot for j in range(A + 1)]
    Q = z ** (4 * A)
    thr = [math.floor(Q * P) for P in Psi]
    nu = [Fraction(thr[0], Q)] + [Fraction(thr[j] - thr[j - 1], Q) for j in range(1, A + 1)]
    phi = [Psi[j] - Fraction(thr[j], Q) for j in range(A + 1)]
    return Psi, nu, phi, Q, thr


ok_top = ok_phi = ok_id = ok_sum = True
for A in range(1, 7):
    for z in (2, 4, 8):
        Psi, nu, phi, Q, thr = bin_law(A, z)
        ok_top &= thr[A] == Q
        ok_phi &= all(0 <= f < Fraction(1, Q) for f in phi)
        diffs = [Psi[0]] + [Psi[j] - Psi[j - 1] for j in range(1, A + 1)]
        phim = [Fraction(0)] + phi  # phi_{-1} = 0
        ok_id &= all(nu[j] - diffs[j] == phim[j] - phi[j] for j in range(A + 1))
        ok_sum &= sum(abs(nu[j] - diffs[j]) for j in range(A + 1)) <= Fraction(2 * A, Q)
check(P1211, "floor(z^(4A_L) Psi_(A_L)) = z^(4A_L) (A_L = 1..6, z = 2, 4, 8)", ok_top)
check(P1211, "rounding errors phi_j lie in [0, z^(-4A_L)) and nu_j - psi_j/psi_<= = phi_(j-1) - phi_j (exact, same range)", ok_phi and ok_id)
check(P1211, "sum_j |nu_j - psi_j/psi_<=| <= 2 A_L z^(-4A_L) (exact, same range)", ok_sum)
check(P1211, "2 sum_(j>A_L) z^(-8j) = 2 z^(-8(A_L+1))/(1 - z^(-8)) <= 4 z^(-8(A_L+1)) for z >= 2 (1/(1 - 2^-8) <= 2)",
      1 / (1 - Fraction(1, 2 ** 8)) <= 2)
ok = True
for A in range(1, 5):
    z = 2
    x = Decimal(1) / Decimal(z ** 8)
    psi = [(-x).exp() * x ** j / math.factorial(j) for j in range(0, 60)]
    psi_le = sum(psi[: A + 1])
    lhs = sum(abs(psi[j] / psi_le - psi[j]) for j in range(A + 1)) + sum(psi[A + 1:])
    ok &= abs(lhs - 2 * (1 - psi_le)) < Decimal(10) ** -60
    ok &= 2 * (1 - psi_le) <= 2 * sum(x ** j for j in range(A + 1, 60)) + Decimal(10) ** -60
check(P1211, "the second sum is 2(1 - psi_<=) <= 2 sum_(j>A_L) z^(-8j) (decimal, 80 digits, z = 2, A_L = 1..4)", ok)
check(P1211, "e^(2 z^-8) <= 2 for z >= 2: 2 z^-8 <= 1/128 < ln 2", Fraction(1, 128) < LN2_LO)
ok = True
for A in range(1, 41):
    for z in range(2, 10):
        Delta = Fraction(4, z ** (8 * (A + 1))) + Fraction(2 * A, z ** (4 * A))
        lhs = 2 * Fraction(z) ** (A - 2) * Delta
        ok &= lhs == Fraction(8, z ** (7 * A + 10)) + Fraction(4 * A, z ** (3 * A + 2))
        ok &= lhs <= Fraction(1, 2 ** 14) + Fraction(A, 2 ** (3 * A))
check(P1211, "2 z^(A_L-2) Delta = 8 z^(-7A_L-10) + 4 A_L z^(-3A_L-2) <= 2^-14 + A_L 2^(-3A_L) (A_L = 1..40, z = 2..9, exact)", ok)
check(P1211, "2^-14 + A_L 2^(-3A_L) < 1/2 for A_L = 1..3000 (A_L 8^(-A_L) decreases)",
      all(Fraction(1, 2 ** 14) + Fraction(A, 2 ** (3 * A)) < Fraction(1, 2) for A in range(1, 3001)))
ok = True
for r in list(range(1, 400)) + [1000, 3000]:
    z = Fraction(2) ** r
    x = 1 / z ** 12
    ok &= 1 / z ** 13 <= x / 2 <= x - x * x and x < Fraction(1, 2)
check(P1211, "z^-13 <= z^-12/2 <= x - x^2 with x = z^-12, and x < 1/2 (exact, z = 2^r, r = 1..399, 1000, 3000)", ok)
ok = True
for r in range(1, 8):
    getcontext().prec = 400
    x = Decimal(2) ** (-12 * r)
    eta1 = (1 - (-2 * x).exp()) / 2
    ok &= x - x * x <= eta1 <= x
getcontext().prec = 80
check(P1211, "eta_1 = (1 - e^(-2 z^-12))/2 lies in [x - x^2, x] (decimal, 400 digits, z = 2^1..2^7)", ok)
ok = True
for _ in range(400):
    y = Decimal(random.randint(0, 10 ** 6)) / Decimal(10 ** 5)
    ok &= 1 - (-y).exp() >= y - y * y / 2 - Decimal(10) ** -70
check(P1211, "1 - e^-y >= y - y^2/2 (decimal spot check, 400 values of y in [0, 10])", ok)
check(P1211, "XOR of independent bits of rates eta_0 and eta_2 has rate eta_0 + eta_2(1 - 2 eta_0) (identity)",
      poly_identity(lambda a, b: a * (1 - b) + b * (1 - a), lambda a, b: a + b * (1 - 2 * a), ["a", "b"]))
ok = True
for _ in range(2000):
    e0 = Fraction(random.randint(0, 4999), 10000)
    e1 = Fraction(random.randint(int(e0 * 10000), 4999), 10000)
    e2 = (e1 - e0) / (1 - 2 * e0)
    ok &= 0 <= e2 < Fraction(1, 2) and e0 + e2 * (1 - 2 * e0) == e1
check(P1211, "eta_2 = (eta_1 - eta_0)/(1 - 2 eta_0) lies in [0, 1/2) and gives rate eta_1 (2000 random rationals "
      "0 <= eta_0 <= eta_1 < 1/2)", ok)
check("Lemma 12.12", "e^(1/2) mu eps <= 2 mu eps", E_HI < 4)

# ===========================================================================
# Lemma 12.13.

P1213 = "proof of Lemma 12.13"
check(P1213, "A/(A+1) - 1/2 = (A-1)/(2(A+1)) (identity after multiplying by 2(A+1))",
      poly_identity(lambda A: 2 * A - (A + 1), lambda A: A - 1, ["A"]))
ok = True
for _ in range(3000):
    A = random.randint(2, 400)
    c = Fraction(random.randint(1, 1000), 1000)
    thr1 = 2 * (A + 1) * (c * A + 1) / (c * (A - 1))
    thr2 = 2 * (A + 1) * (A + 1 / c) / (A - 1)
    ok &= thr1 == thr2
    ell = thr1 * (1 + Fraction(random.randint(0, 3000), 1000))
    # c log N > c (A/(A+1)) log m - c A; this is at least 1 + (c/2) log m at the threshold and beyond.
    ok &= c * Fraction(A, A + 1) * ell - c * A >= 1 + c / 2 * ell
check(P1213, "the onset log m >= 2(A+1)(A+1/c_L)/(A-1) is the stated equivalent form, and beyond it "
      "c_L log N >= 1 + c_S log m with c_S = c_L/2 (3000 random rationals, exact)", ok)

# ===========================================================================
# Corollary 12.14.


def iroot_ceil(n, k):
    """Least integer w with w^k >= n."""
    w = 1 << ((n.bit_length() + k - 1) // k)
    lo, hi = 0, w
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


ok = True
vals = []
for AL in (14, 15, 20, 30):
    for A in (16, 24, 32, 48, 100):
        e = (2 * AL + 3) * (AL + 1)
        w = iroot_ceil(2 ** e, 5 * A)
        ok &= w ** (5 * A) >= 2 ** e > (w - 1) ** (5 * A)
        if AL == 14 and A == 16:
            vals.append(f"A_L=14, A=16: w_act={w}")
check("proof of Corollary 12.14", "w >= w_act = ceil(2^((2A_L+3)(A_L+1)/(5A))) gives w^(5A) >= 2^((2A_L+3)(A_L+1)) "
      "(A_L = 14, 15, 20, 30; A = 16, 24, 32, 48, 100; exact integer roots)", ok, "; ".join(vals))

# ===========================================================================
# Corollary 12.15.

P1215 = "proof of Corollary 12.15"
check(P1215, "(log 3)^3 > 3: log2 3 > 3/2 (2^3 < 3^2) and (3/2)^3 > 3", log2_3_lower(3, 2) and Fraction(3, 2) ** 3 > 3)
check(P1215, "the copying circuit has m + m + m = 3m units at the heads and 4m counting both ends; (log 3)^4 > 6 >= 4",
      log2_3_lower(157, 100) and Fraction(157, 100) ** 4 > 4)

# ===========================================================================
# Lemma 12.16.

P1216 = "proof of Lemma 12.16"


def desc_row(N, d, row):
    """The circuit of the proof on one row: h_(i,j) = (h_(i-1,j) and not x_i) or (h_(i-1,j-1) and x_i);
    bit b of address l is the OR of the terms h_(i-1,l-1) and x_i over the i whose number i-1 has bit b set.
    Returns the addresses (as a - 1) and the number of gates."""
    gates = 0
    h = [1] + [0] * d  # h_(0,j)
    terms = {}  # (i, l) -> value of h_(i-1,l-1) and x_i
    for i in range(1, N + 1):
        x = row[i - 1]
        nx = 1 - x
        gates += 1
        new = [h[0] & nx]
        gates += 1
        for j in range(1, d + 1):
            t1 = h[j] & nx
            t2 = h[j - 1] & x
            terms[(i, j)] = t2
            new.append(t1 | t2)
            gates += 3
        h = new
    L = ceil_log2(N)
    addrs = []
    for l in range(1, d + 1):
        a = 0
        for b in range(L):
            ins = [terms[(i, l)] for i in range(1, N + 1) if ((i - 1) >> b) & 1]
            gates += max(len(ins) - 1, 0)
            if any(ins):
                a |= 1 << b
        addrs.append(a)
    return addrs, gates


ok_out = ok_cnt = True
for N in range(1, 9):
    for d in range(1, min(N, 3) + 1):
        for S in itertools.combinations(range(N), d):
            row = [1 if i in S else 0 for i in range(N)]
            addrs, g = desc_row(N, d, row)
            ok_out &= addrs == list(S)
            ok_cnt &= g <= N * (3 * d + 4) + N * d * ceil_log2(N)
check(P1216, "the circuit of the proof outputs the support in increasing order, written as a - 1 (every row of weight d', N <= 8, d' <= 3)", ok_out)
check(P1216, "it has at most N(3d'+4) + N d' ceil(log N) gates (same rows)", ok_cnt)
# Size in the measure of Definition 3.1: each gate with at most two wires counts at most 3; each output port
# counts 2 with its wire; the table needs the two constants; N input ports; 3 units for the passed bit.
check(P1216, "3(N(3d'+4) + N d' L) + N + 2(d' L + 2^d') + 2 + 3 <= 24 N d'(L+1) + 2^(d'+1) + 9 for N, d' >= 1, L >= 0",
      poly_nonneg(lambda N, d, L: (24 * N * d * (L + 1) + 9) - (3 * (N * (3 * d + 4) + N * d * L) + N + 2 * d * L + 2 + 3), [1, 1, 0]))
check(P1216, "24 N d'(L+1) + 2^(d'+1) + 9 <= 64(N d'(L+1) + 2^d'): with X = N d'(L+1) >= 1 and D = 2^d' >= 2, "
      "the difference is 40X + 62D - 9 >= 0",
      poly_identity(lambda X, D: 64 * (X + D) - (24 * X + 2 * D + 9), lambda X, D: 40 * X + 62 * D - 9, ["X", "D"])
      and poly_nonneg(lambda X, D: 40 * X + 62 * D - 9, [1, 2]))

# ===========================================================================
# Corollary 12.17.

P1217 = "proof of Corollary 12.17"
ok = True
for N in range(1, 71):
    for d in range(0, N + 1):
        C = math.comb(N, d)
        ok &= C <= 2 ** N
        lhs = Fraction(2 ** (2 * N) // C, 2 ** (2 * N))
        mid = (1 - Fraction(C, 2 ** (2 * N))) / C
        ok &= lhs >= mid >= (1 - Fraction(1, 2 ** N)) / C
check(P1217, "C(N,d') <= 2^N and floor(2^(2N)/C) 2^(-2N) >= (1 - C 2^(-2N))/C >= (1 - 2^-N)/C (N = 1..70, every d', exact)", ok)
check(P1217, "(1 - 2^-N)^K >= 1 - K 2^-N (N = 1..12, K = 0..300, exact)",
      all((1 - Fraction(1, 2 ** N)) ** K >= 1 - Fraction(K, 2 ** N) for N in range(1, 13) for K in range(301)))

# ===========================================================================
# Remark 12.18.

check("Remark 12.18", "with A_L >= 14: arity d + 2A_L >= d + 28 and stretch 1/(2(A_L+1)) <= 1/30 (A_L = 14..2000)",
      all(2 * A >= 28 and Fraction(1, 2 * (A + 1)) <= Fraction(1, 30) for A in range(14, 2001)))

finish()
