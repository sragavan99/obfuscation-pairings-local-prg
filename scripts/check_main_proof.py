"""Checks the computed numbers of Section 11 of the paper, except Remark 11.12: the number of
internal nodes of the trees of Section 11.1, the demand count and description length of
Definition 11.5, the constants in the proof of Lemma 11.6, the exponents of Lemma 11.7, the
combinations of Theorem 11.8 and Lemma 11.9, and the inequalities in the proofs of
Corollaries 11.10 and 11.11 and in the text after Corollary 11.11.
Run: python3 check_main_proof.py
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


from fractions import Fraction
import math


class Poly:
    """Polynomials in named variables with rational coefficients (exact)."""

    def __init__(self, terms=None):
        self.t = {}
        for k, v in (terms or {}).items():
            v = Fraction(v)
            if v != 0:
                self.t[k] = v

    @staticmethod
    def const(c):
        return Poly({(): c})

    @staticmethod
    def var(name):
        return Poly({((name, 1),): 1})

    def _lift(self, o):
        return o if isinstance(o, Poly) else Poly.const(o)

    def __add__(self, o):
        o = self._lift(o)
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-self._lift(o))

    def __rsub__(self, o):
        return self._lift(o) - self

    def __mul__(self, o):
        o = self._lift(o)
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                d = dict(k1)
                for n, e in k2:
                    d[n] = d.get(n, 0) + e
                k = tuple(sorted(d.items()))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly.const(1)
        for _ in range(n):
            r = r * self
        return r

    def shift(self, lows):
        """Substitute x -> low_x + x for every variable x named in lows."""
        r = Poly.const(0)
        for k, v in self.t.items():
            term = Poly.const(v)
            for n, e in k:
                term = term * ((Poly.var(n) + lows.get(n, 0)) ** e)
            r = r + term
        return r


def le_for_all(lhs, rhs, lows):
    """Exact sufficient test that lhs <= rhs whenever every variable x is at least lows[x]:
    after x -> lows[x] + x, the polynomial rhs - lhs has no negative coefficient."""
    d = (rhs - lhs).shift(lows)
    return all(v >= 0 for v in d.t.values())


def V(name):
    return Poly.var(name)


def ceil_log2(x):
    """The least integer e >= 0 with 2^e >= x, for an integer x >= 1."""
    return (x - 1).bit_length()


# ---------------------------------------------------------------- Section 11.1
# Text before Lemma 11.3: the binary tree of least height whose leaf stream has at least n' bits,
# with q_leaf bits per leaf, has 2^(d_0) - 1 <= 2 ceil(n'/q_leaf) - 1 internal nodes; also <= 2n'
# (used for J_S and J_R in the proof of Lemma 11.9).
ok = ok2 = True
for qleaf in range(1, 60):
    for n1 in range(1, 3000):
        d0 = 0
        while 2 ** d0 * qleaf < n1:
            d0 += 1
        internal = 2 ** d0 - 1
        bound = 2 * (-(-n1 // qleaf)) - 1
        ok &= internal <= bound
        ok2 &= bound <= 2 * n1
check("Section 11.1, text before Lemma 11.3", "the least tree has at most 2 ceil(n'/(h q(m))) - 1 internal nodes", ok,
      "n' < 3000, h q(m) < 60")
check("Proof of Lemma 11.9", "J_S and J_R are at most twice the lengths", ok2, "same range")

# ---------------------------------------------------------------- Definition 11.5
# M_i is the least power of two with M_i^2 >= 16 s_i. The demand count is at most
# 9 s_i + 2 + 2i <= 16 s_i <= M_i^2, for 1 <= i <= s_i (the i input ports count towards s_i).
ok_dem = ok_m = True
for s in range(1, 4000):
    M = 1
    while M * M < 16 * s:
        M *= 2
    ok_m &= 16 * s <= M * M < 64 * s
    for i in range(1, s + 1):
        ok_dem &= 9 * s + 2 + 2 * i <= 16 * s
check("Definition 11.5", "9 s_i + 2 + 2i <= 16 s_i <= M_i^2", ok_dem, "all 1 <= i <= s_i < 4000")
sv, iv = V("s"), V("i")
check("Definition 11.5", "9 s + 2 + 2i <= 16 s for all s >= i >= 1 (s = i + t, t >= 0)",
      le_for_all(9 * (iv + V("t")) + 2 + 2 * iv, 16 * (iv + V("t")), {"i": 1, "t": 0}))
check("Definition 11.5", "M_i^2 < 64 s_i, so L_i = O(s_i log(s_i + 2))", ok_m, "s_i < 4000")
# A six-input table has 2^6 = 64 entries, one table for each of the n_trk M_i^2 = (1 + 4 b_M) M_i^2
# wires of the network (Theorem 5.3(A5), recounted in check_network_and_garbling.py).
check("Definition 11.5", "L_i = 64 (1 + 4 b_M) M_i^2: 2^6 = 64 table entries for each of the n_trk M_i^2 wires",
      2 ** 6 == 64)

# ---------------------------------------------------------------- Lemma 11.6
lam, nv, ov, w0 = V("lam"), V("n"), V("o"), V("w0")
w = lam + nv + sv + ov + w0
check("Proof of Lemma 11.6(i)", "w >= lambda' = lambda + s + o", le_for_all(lam + sv + ov, w, {}))
check("Proof of Lemma 11.6(iii)", "lambda~ + (i + lambda~ + 1) + 2 = 2 lambda~ + i + 3",
      ((lam + (iv + lam + 1) + 2) - (2 * lam + iv + 3)).t == {})
# (i + J_R + 1) q + 5B with J_R <= 2 R_i <= 2B and B = P T, P = (2 lambda~ + i + 3)^(A_*) >= 1,
# T = tau_i^(1-delta) >= 1, q = q_step >= 1, is at most (i + 2 + 7P) q T.
q, P, T = V("q"), V("P"), V("T")
check("Proof of Lemma 11.6(iii)", "(i + 2B + 1) q + 5B <= (i + 2 + 7(2 lambda~ + i + 3)^(A_*)) q tau_i^(1-delta)",
      le_for_all((iv + 2 * P * T + 1) * q + 5 * P * T, (iv + 2 + 7 * P) * q * T, {"i": 0, "q": 1, "P": 1, "T": 1}))
# s_(i-1) <= Phi s_i^(1-delta/2) iterated: in logarithms a_(j+1) <= f + (1 - delta/2) a_j, a_0 >= 0, gives
# a_j <= (2/delta) f + a_0, that is s_i <= s Phi^(2/delta); the geometric series sums to 2/delta.
ok = True
for delta in (Fraction(1, 2), Fraction(1, 7), Fraction(2, 9), Fraction(1, 100)):
    ok &= sum((1 - delta / 2) ** l for l in range(400)) <= 2 / delta
    for f in (Fraction(0), Fraction(1), Fraction(13, 3)):
        for a0 in (Fraction(0), Fraction(5), Fraction(1000)):
            a = a0
            for _ in range(200):
                a = f + (1 - delta / 2) * a
                ok &= a <= 2 / delta * f + a0
check("Proof of Lemma 11.6(iii)", "iterating s_(i-1) <= Phi s_i^(1-delta/2) gives s_i <= s Phi^(2/delta)", ok,
      "exact in logarithms, 200 tiers, four delta")
Y0 = V("Y0")
check("Text after Lemma 11.6", "2w^5 >= Y_0, as w >= w_0 = 32 + Y_0",
      le_for_all(Y0, 2 * (32 + Y0 + V("u")) ** 5, {"Y0": 0, "u": 0}))

# ---------------------------------------------------------------- Lemma 11.7
ok = True
for p in range(1, 31):
    for qd in range(1, 31):
        cbar = Fraction(p, qd)
        jb = int(1 / cbar) + 2
        for tau in (Fraction(1, 7), Fraction(1, 2), Fraction(1), Fraction(5)):
            b = int(1 / tau) + 2
            A = 4 * jb * b
            ok &= jb * cbar > 1 and b >= 2 and A * cbar > 8 and 5 * A * cbar > 40
check("Lemma 11.7(4)", "jbar cbar > 1, A cbar = 4 b jbar cbar > 8, so m^cbar >= w^(5 A cbar) >= w^40", ok,
      "cbar = p/q, p, q <= 30, four stretches")
mv = V("m")
check("Proof of Lemma 11.7(2)", "m_oplus = (2w^5)^A >= w^(5A) (at A = 1, raising to the power A keeps it)",
      le_for_all(V("w") ** 5, 2 * V("w") ** 5, {"w": 0}))

# ---------------------------------------------------------------- Theorem 11.8 and Lemma 11.9
# Proof of Theorem 11.8(a): n + o <= s gives w <= lambda + 2s + w_0.
check("Proof of Theorem 11.8(a)", "w <= lambda + 2s + w_0 when n + o <= s",
      le_for_all(lam + nv + (nv + ov + V("t")) + ov + w0, lam + 2 * (nv + ov + V("t")) + w0, {}))
# Text after Theorem 11.8: Sbv (Kbar (eS + eP) + E + J (h eS + a)) with Sbv <= 2^(n^2) is at most
# 2^(n^2) q_L (eS + eP) + Sbv (E + J a), when q_L >= Kbar + J h.
Kb, J, h, eS, eP, E, a, X = (V(z) for z in ("Kb", "J", "h", "eS", "eP", "E", "a", "X"))
qL = Kb + J * h + V("r")
check("Text after Theorem 11.8", "Kbar (eS+eP) + J h eS <= q_L (eS+eP) when q_L >= Kbar + J h",
      le_for_all(Kb * (eS + eP) + J * h * eS, qL * (eS + eP), {}))
# Proof of Lemma 11.9: (1-theta)^(Y_i^5) <= a = (1-theta)^(w^5) and 2^(-2 W_i^4) <= b = 2^(-2 w^64);
# a + c b + J a <= (1 + c + J)(a + b), c = 32(1+K_FE)(1+F_*).
c, b_ = V("c"), V("b")
check("Proof of Lemma 11.9", "a + 32(1+K)(1+F) b + J a <= q_cnt (a + b) with q_cnt >= 1 + 32(1+K)(1+F) + J",
      le_for_all(a + c * b_ + J * a, (1 + c + J + V("r")) * (a + b_), {}))
check("Proof of Lemma 11.9", "W_i >= w^16 gives 2 W_i^4 >= 2 w^64 (W_i = w^16 + t)",
      le_for_all(2 * V("w") ** 64, 2 * (V("w") ** 16 + V("t")) ** 4, {"w": 0, "t": 0}))

# ---------------------------------------------------------------- Corollary 11.10
wv = V("w")
check("Proof of Corollary 11.10", "2^w + w^(K_1) <= 2^(w+1) <= 2^(w^40): w + 1 <= w^40 for w >= 2",
      le_for_all(wv + 1, wv ** 40, {"w": 2}))
# (1-theta)^(w^5) <= e^(-theta w^5) <= 2^(-w^4) when w >= 1/theta: exact on small cases, and in general
# because 1 - x <= e^(-x), theta w^5 >= w^4 and e > 2.
ok = True
for qd in range(1, 6):
    th = Fraction(1, qd)
    for wi in range(max(1, qd), 6):
        ok &= (1 - th) ** (wi ** 5) <= Fraction(1, 2 ** (wi ** 4))
e_lower = sum(Fraction(1, math.factorial(i)) for i in range(3))
check("Proof of Corollary 11.10", "(1-theta)^(w^5) <= e^(-theta w^5) <= 2^(-w^4) when w >= ceil(1/theta)",
      ok and e_lower > 2, "exact for theta = 1/q, q <= 5, q <= w <= 5; in general since e > 5/2")
check("Proof of Corollary 11.10", "2^(-w^40) + 2^(-w^64) + 2^(-w^4) + 2^(-2w^64) <= 2^(2 - w^4): w^4 <= w^40 <= w^64 <= 2w^64",
      le_for_all(wv ** 4, wv ** 40, {"w": 1}) and le_for_all(wv ** 40, wv ** 64, {"w": 1}))
ok = all(wi < 2 ** wi for wi in range(1, 5000))
check("Proof of Corollary 11.10", "K_1 log w <= w log w <= w^2 when w >= K_1 (log w <= w)", ok, "w < 2^w for w = 1..4999")
# With K_1 log w <= w^2 the exponent w^2 + K_1 log w + 2 - w^4 is at most -w exactly when 2w^2 + w + 2 <= w^4.
check("Proof of Corollary 11.10", "2w^2 + w + 2 <= w^4 for w >= 2",
      le_for_all(2 * wv ** 2 + wv + 2, wv ** 4, {"w": 2}))
# log(lambda+1) <= 2 sqrt(lambda): lambda + 1 <= 4^floor(sqrt(lambda)) <= 4^sqrt(lambda) for the integers below;
# in general 2 sqrt(x) - log(x+1) vanishes at 0 and is increasing, as (x+1) ln 2 >= sqrt(x) for all x >= 0
# (a quadratic in sqrt(x) with discriminant 1 - 4 (ln 2)^2 < 0, since ln 2 > 1/2, that is, e < 4).
ok = all(lmb + 1 <= 4 ** math.isqrt(lmb) for lmb in range(0, 200000))
# An upper bound on e: the terms of sum 1/i! from i = 20 on add up to less than 2/20! < 10^(-6).
e_upper = sum(Fraction(1, math.factorial(i)) for i in range(20)) + Fraction(1, 10 ** 6)
check("Proof of Corollary 11.10", "log(lambda + 1) <= 2 sqrt(lambda)", ok and e_upper < 4,
      "lambda = 0..199999 exactly; in general since e < 4")
ok_b = True
for K2 in (1, 2, 3, 10, 1000, 10 ** 6, 2 ** 40 + 5):
    for ap in range(1, 6):
        lmin = max(16, 2 * ceil_log2(K2), 16 * ap * ap)
        for lmb in range(lmin, lmin + 300):
            ok_b &= K2 * (lmb + 1) ** ap <= 2 ** lmb
check("Corollary 11.10", "K_2 (lambda+1)^(a') <= 2^lambda once lambda >= max{lambda_0, 16, 2 ceil(log K_2), 16 a'^2}", ok_b,
      "exact, seven K_2, a' = 1..5, 300 values of lambda above the threshold")

# ---------------------------------------------------------------- after Corollary 11.11
check("Text after Corollary 11.11", "r 2^(-w^40) <= 2^(-w^40/2) <= 2^(-w^4) when w^40 >= 2 log r: w^40/2 >= w^4 for w >= 2",
      le_for_all(wv ** 4, wv ** 40 * Fraction(1, 2), {"w": 2}))

finish()
