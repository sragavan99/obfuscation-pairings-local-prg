"""Checks the computed numbers of Sections 8, 9 (except Lemma 9.6) and 10 of the paper: the digit
facts and counts of the column selection of Section 8 (recounted by enumeration on small sizes),
the demand count of Definition 9.2, the pointer bound after Definition 9.3, the constants in the
proofs of Lemma 9.7 and Theorems 9.9 and 9.10 (Theorem 9.9 also end to end on exact small
instances), and the counts and constants of Section 10: Lemmas 10.2, 10.5, 10.6, 10.7 and
Remark 10.8, including the gate counts of the small circuits that the proof of Lemma 10.7 uses.
Run: python3 check_fe_counts.py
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
import itertools
import math
import random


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


def least_pow2(x):
    w = 1
    while w < x:
        w *= 2
    return w


def int_root_ceil(x, r):
    """The least integer y >= 1 with y^r >= x."""
    lo, hi = 1, 1
    while hi ** r < x:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** r >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


# ====================================================================== Section 8
# Text after Definition 8.1: e is the least integer with 4^e >= r + 1, D = 2^e; then
# 0 <= Sigma <= r < 4^e = D^2, and D^2 <= 4r.
rs = list(range(1, 20001)) + [2 ** s + d for s in range(15, 201) for d in (-1, 0, 1)]
ok = True
for r in rs:
    e = 0
    while 4 ** e < r + 1:
        e += 1
    D = 2 ** e
    ok &= r < D * D <= 4 * r and D >= 2
check("Section 8.1, text after Definition 8.1", "r < 4^e = D^2 <= 4r and D >= 2", ok,
      "r = 1..20000 and 2^s - 1, 2^s, 2^s + 1 for s = 15..200")

# Text after Definition 8.3: the shares of one private sum take two exponentiations for
# [(r_2^T A_2)_j]_2 (r_2 has two entries), two for each of the two [(r_0^T A_0 W_0)_(iota,j)]_1, and one
# for each of the six elements of sh^hi(x), sh^lo(x) at each x in [0, D).
ok = True
for D in (2, 4, 8, 16, 1024):
    ex = [("rA2", c) for c in range(2)] + [("rAW", iota, c) for iota in (1, 2) for c in range(2)]
    ex += [(half, x, el) for half in ("hi", "lo") for x in range(D) for el in range(3)]
    ok &= len(ex) == 6 * D + 6
check("Section 8.2, text after Definition 8.3", "6D + 6 exponentiations per private sum", ok, "enumerated, D = 2..1024")

# Lemma 8.4(b), (c), (d): enumerate the data of Definition 8.3 for small sizes.
ok_b = ok_c1 = ok_c2 = ok_c3 = ok_c4 = ok_d = True
for e in (1, 2, 3):
    D = 2 ** e
    for npay in (1, 2, 3):
        L = 1 + 2 * npay
        for G in (1, 2, 3):
            for Mm in (1, 2):
                Z = G * Mm
                triples = [(g, mm) for g in range(G) for mm in range(Mm)]
                inv = list(itertools.product(range(D), range(D), range(L), (1, 2), (1, 2)))
                ok_b &= len(inv) == 4 * L * D * D
                shift_bits = [(tr, which, bit) for tr in triples for which in (1, 2) for bit in range(e)]
                masks = [(tr, mk) for tr in triples for mk in range(3)]
                draws = [(u, g, i, ent) for u in range(L) for g in range(G) for i in range(D) for ent in range(4)]
                draws += [(u, mm, j, ent) for u in range(L) for mm in range(Mm) for j in range(D) for ent in range(2)]
                ok_c1 &= len(shift_bits) == 2 * e * Z and len(masks) == 3 * Z and len(draws) == L * D * (4 * G + 2 * Mm)
                first = [("one",)]
                second = [("one",)]
                for tr in triples:
                    for i in range(D):
                        for u in range(L):
                            for a in (1, 2):
                                for b in (1, 2):
                                    first.append((tr, "R", i, u, a, b))
                                    first.append((tr, "shiftedR", i, u, a, b))
                        for u in range(1, npay + 1):
                            first.append((tr, "bit", i, u))
                    for j in range(D):
                        for u in range(L):
                            for b in (1, 2):
                                second.append((tr, "q", j, u, b))
                                second.append((tr, "shiftedq", j, u, b))
                        for u in range(npay + 1, L):
                            second.append((tr, "bit", j, u))
                n = len(first) + len(second)
                ok_c2 &= n == 2 + 8 * L * D * Z + 4 * L * D * Z + 2 * npay * D * Z
                ok_c3 &= n == 12 * L * D * Z + (L - 1) * D * Z + 2
                ok_c4 &= n <= 13 * L * D * Z <= 32 * L * D * Z
                keys = [(tr, i, j, u, comp) for tr in triples for i in range(D) for j in range(D) for u in range(L)
                        for comp in (1, 2)]
                ok_d &= len(keys) == 2 * L * D * D * Z
rng = "enumerated, D in {2,4,8}, n_pay in {1,2,3}, |G| in {1,2,3}, |M_nu| in {1,2}"
check("Lemma 8.4(b)", "four invocations per guess and index u in [0, L): 4 L D^2 in all", ok_b, rng)
check("Lemma 8.4(c)", "2eZ shift bits, 3Z masks and L D (4|G| + 2|M_nu|) random field elements", ok_c1, rng)
check("Proof of Lemma 8.4(c)", "the entries number 2 + 8LDZ + 4LDZ + 2 n_pay DZ", ok_c2, rng)
check("Proof of Lemma 8.4(c)", "this equals 12LDZ + (L-1)DZ + 2", ok_c3, rng)
check("Lemma 8.4(c) and text after Lemma 8.4", "the entries number at most 13LDZ <= 32LDZ", ok_c4, rng)
check("Lemma 8.4(d)", "there are 2 L D^2 Z key columns", ok_d, rng)
Lv, Dv, Zv = V("L"), V("D"), V("Z")
check("Proof of Lemma 8.4(c)", "12LDZ + (L-1)DZ + 2 <= 13LDZ whenever DZ >= 2",
      le_for_all(12 * Lv * Dv * Zv + (Lv - 1) * Dv * Zv + 2, 13 * Lv * Dv * Zv, {"L": 1, "D": 2, "Z": 1}))

# Proof of Lemma 8.5: exactly one guess has Delta = 0, it is the digits XOR the shifts, and
# |Delta| <= max{r, D^2 - 1} < D^2.
ok_one = ok_range = ok_delta = True
for e in (1, 2, 3):
    D = 2 ** e
    r = 4 ** e - 1  # the largest r with this e; smaller r only restrict Sigma
    for Sig in range(r + 1):
        hi, lo = divmod(Sig, D)
        for x1 in range(D):
            for x2 in range(D):
                zeros = []
                for i in range(D):
                    for j in range(D):
                        v = D * (i ^ x1) + (j ^ x2)
                        ok_range &= 0 <= v <= D * D - 1
                        delta = Sig - v
                        ok_delta &= abs(delta) <= max(r, D * D - 1) < D * D
                        if delta == 0:
                            zeros.append((i, j))
                ok_one &= zeros == [(hi ^ x1, lo ^ x2)]
rng = "all Sigma <= r = 4^e - 1, all shifts, e = 1, 2, 3"
check("Proof of Lemma 8.5", "0 <= D(i xor xi_1) + (j xor xi_2) <= D^2 - 1", ok_range, rng)
check("Proof of Lemma 8.5", "|Delta| <= max{r_nu, D^2 - 1} < D^2", ok_delta, rng)
check("Lemma 8.5(a)", "the flag is zero at exactly one guess, (Sigma^hi xor xi_1, Sigma^lo xor xi_2)", ok_one, rng)

# ====================================================================== Section 9
# Definition 9.2: no active inputs, both constants, no gates, one output reading the constant 0.
# Demand count (Definition 3.8): nbar + 2 + n_gate + o + sum_w max(0, dem(w) - 2).
dem = {"const0": 1, "const1": 0}
dcount = 0 + 2 + 0 + 1 + sum(max(0, d - 2) for d in dem.values())
check("Definition 9.2", "the demand count of the circuit for an empty output list is 3 <= M^2", dcount == 3 and 3 <= 2 * 2,
      dcount)

k_ = V("k")
# Lemma 9.5 and its proof: the fields of the quadratic scheme of Definition 3.20 at one level, with
# n1 = |z_{1,t}|, n2 = |z_{2,t}| and |W_t| omissions; each omission removes two entries of y_0 and one of y_2.
n1, n2, Wt = V("n1"), V("n2"), V("W")
shape = lambda r, c: r * c
pk_g1 = shape(2, 3) + shape(2, 2 * n2 + 2 * n1) + shape(2, n1)  # A_0, A_0 W_0, A_1
pk_g2 = shape(2, n1) + shape(2, n2)  # A_1, A_2
ct_g1 = 3 + n1 + (2 * n2 + 2 * n1) - 2 * Wt  # c_0, y_1, y_0
ct_g2 = n2 - Wt  # y_2
check("Lemma 9.5", "public key of a level: (6 + 6|z_1| + 4|z_2|) elements of G_1 and (2|z_1| + 2|z_2|) of G_2",
      (pk_g1 - (6 + 6 * n1 + 4 * n2)).t == {} and (pk_g2 - (2 * n1 + 2 * n2)).t == {})
check("Lemma 9.5", "ciphertext of a level: (3 + 3|z_1| + 2|z_2| - 2|W_t|) elements of G_1 and (|z_2| - |W_t|) of G_2",
      (ct_g1 - (3 + 3 * n1 + 2 * n2 - 2 * Wt)).t == {} and (ct_g2 - (n2 - Wt)).t == {})
check("Text after Definition 9.3", "(k+1) + 2k(k+1) <= 4(k+1)^2 for every k >= 0",
      le_for_all((k_ + 1) + 2 * k_ * (k_ + 1), 4 * (k_ + 1) ** 2, {"k": 0}))

check("Proof of Lemma 9.7", "6D + 6 <= 9D for D >= 2", le_for_all(6 * Dv + 6, 9 * Dv, {"D": 2}))
ok = True
for y in range(5, 13):
    Y = 2 ** y
    for H in range(1, 80):
        nG = Y ** H  # the largest n_G allowed by n_G <= M <= Y^H
        ok &= ceil_log2(nG + 2) <= 3 + H * y <= (3 + H) * Y
check("Proof of Lemma 9.7", "ceil(log(n_G + 2)) <= 3 + H log Y <= (3 + H) Y when n_G <= Y^H", ok,
      "Y = 2^5..2^12, H = 1..79")

# Proof of Theorem 9.9, the claim Y <= Ybar_0 (lambda + n + 2) tau^(1/H), with its constants
# 33, 35 and 36. X = (lambda + n + 2) tau^(1/H); "S <= K X" is checked as S^H <= (K (lambda+n+2))^H tau.
ok33 = ok35 = okY = okS = True
cnt = 0
for Y0 in (32, 64, 1024):
    for (kk, jb, b) in ((6, 2, 2), (30, 3, 3), (12, 5, 4)):
        for lam in (1, 2, 5, 40):
            for nn in (1, 3, 17):
                for H in (8, 64, 1008):
                    for tf in (1, 2, 3, 2 ** 20 + 1, 5 ** 100, 2 ** 3000):
                        c = int_root_ceil(tf, H)
                        S = Y0 + lam + nn + 32 + kk + jb + b + c
                        Y = least_pow2(S)
                        base = lam + nn + 2
                        cnt += 1
                        okY &= Y < 2 * S
                        ok33 &= (lam + nn) ** H <= base ** H * tf  # lambda + n <= X
                        ok33 &= tf <= base ** H * tf  # tau^(1/H) <= X
                        okS &= S ** H <= ((Y0 + 35 + kk + jb + b) * base) ** H * tf
                        Ybar0 = 2 * (Y0 + 36 + kk + jb + b)
                        ok35 &= Y ** H < (Ybar0 * base) ** H * tf
rng = f"{cnt} exact instances"
check("Proof of Theorem 9.9", "Y < 2 S, where S is the sum of Definition 3.17 that Y is the least power of two above", okY, rng)
check("Proof of Theorem 9.9", "lambda + n <= X and tau_f^(1/H) <= X", ok33, rng)
check("Proof of Theorem 9.9", "the sum S is at most (Y_0 + 35 + k + jbar + b) X", okS, rng)
check("Proof of Theorem 9.9", "Y < Ybar_0 X with Ybar_0 = 2(Y_0 + 36 + k + jbar + b) (Definition 9.8)", ok35, rng)

# Theorem 9.9 end to end on exact small instances: toy gamma, E_1, C_H (before replacement); the
# constants E_*, H, C_H, Ybar_0, A_* as in Definition 9.8; the inequality raised to the power 4q
# (gamma = p/q) so that every exponent is an integer.
ok_disp = ok_eh = ok_ch = ok_ast = ok_x = True
cnt = 0
for gamma in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 7)):
    for E1 in (1, 4):
        for C0 in (Fraction(1), Fraction(7, 3), Fraction(1000)):
            for (Y0, kk, jb, b) in ((32, 6, 2, 2), (64, 6, 3, 3)):
                Estar = 2 + E1 + 8 * jb * (b + 1)
                Hmin = 16 * (1 + jb) * (1 + b) * (1 + kk)
                H = max(Hmin, math.ceil(4 * Estar / gamma))
                CH = 2 ** (2 * b + 6) * math.ceil(C0)
                Ybar0 = 2 * (Y0 + 36 + kk + jb + b)
                Astar = 2 + Estar + ceil_log2(2 + CH * Ybar0 ** Estar)
                ok_eh &= Fraction(Estar, H) <= gamma / 4
                ok_ch &= CH * Ybar0 ** Estar <= 2 ** (Astar - Estar - 2)
                ok_x &= 2 ** (2 * b + 6) * C0 <= CH and E1 + 8 * jb * (b + 1) < Estar
                p, q = gamma.numerator, gamma.denominator
                for lam in (1, 3):
                    for nn in (1, 2):
                        for tf in (1, 2, 3 ** 50, 2 ** 900 + 1):
                            S = Y0 + lam + nn + 32 + kk + jb + b + int_root_ceil(tf, H)
                            Y = least_pow2(S)
                            lhs = (CH * Y ** Estar) ** (4 * q) * tf ** (4 * q - 2 * p)
                            rhs = (lam + nn + 2) ** (4 * q * Astar) * tf ** (4 * q - p)
                            ok_disp &= lhs <= rhs
                            ok_ast &= 2 ** (Astar - Estar - 2) * (lam + nn + 2) ** Estar <= (lam + nn + 2) ** Astar
                            cnt += 1
rng = f"{cnt} exact instances with toy gamma, E_1 and C_H"
check("Proof of Theorem 9.9", "E_*/H <= gamma/4", ok_eh, rng)
check("Proof of Theorem 9.9", "C_H Ybar_0^(E_*) <= 2^(A_* - E_* - 2)", ok_ch, rng)
check("Proof of Theorem 9.9", "2^(2b+6) C_H (before replacement) <= C_H, and E_1 + 8 jbar (b+1) < E_*", ok_x, rng)
check("Proof of Theorem 9.9", "2^(A_*-E_*-2) (lambda+n+2)^(E_*) <= (lambda+n+2)^(A_*)", ok_ast, rng)
check("Theorem 9.9", "C_H Y^(E_*) tau_f^(1-1/J_0) <= (lambda+n+2)^(A_*) tau_f^(1-delta)", ok_disp, rng)

# Proof of Theorem 9.10: with B = (lambda+n+2)^(A_*) tau_f^(1-delta) >= 4, the padded circuit has size
# at most 4B + 1, and floor(5B) - (4B + 1) > B - 2 >= 2.
ok_b4 = all((l + n + 2) ** A >= 4 for l in range(1, 5) for n in range(1, 5) for A in range(2, 8))
check("Proof of Theorem 9.10", "the bound B is at least 4 (lambda, n >= 1, tau_f >= 1, A_* >= 2)", ok_b4)
ok = True
for num in range(4 * 97, 60 * 97):
    B = Fraction(num, 97)
    ok &= (5 * B).__floor__() - (4 * B + 1) > B - 2 >= 2
check("Proof of Theorem 9.10", "floor(5B) - (4B + 1) > B - 2 >= 2 for B >= 4", ok, "B = j/97, 4 <= B < 60")
ok = all(any(2 * a + 3 * c == n for a in range(n // 2 + 1) for c in range(n // 3 + 1)) for n in range(2, 400))
check("Proof of Theorem 9.10", "every integer at least 2 is a sum of twos and threes", ok, "n = 2..399")
check("Proof of Theorem 9.10", "under Definition 3.1 a unary gate adds 1 + 1 = 2 and a binary gate 1 + 2 = 3",
      1 + 1 == 2 and 1 + 2 == 3)

# ====================================================================== Section 10
# Lemma 10.2, proof: a uniform 2x2 matrix over F_p is singular with probability < 2/p; a column is
# zero with probability 1/p^2.
ok_sing = ok_zero = True
vals = []
for p in (2, 3, 5, 7, 11):
    sing = sum(1 for a, b, c, d in itertools.product(range(p), repeat=4) if (a * d - b * c) % p == 0)
    vals.append(sing)
    ok_sing &= sing == p ** 3 + p ** 2 - p and Fraction(sing, p ** 4) < Fraction(2, p)
    zero = sum(1 for a, b in itertools.product(range(p), repeat=2) if a == 0 and b == 0)
    ok_zero &= Fraction(zero, p * p) == Fraction(1, p * p)
check("Proof of Lemma 10.2", "P[singular 2x2] = (p^3+p^2-p)/p^4 < 2/p", ok_sing, f"singular counts {vals} for p = 2,3,5,7,11")
check("Proof of Lemma 10.2", "P[zero column] = 1/p^2", ok_zero)
G_, Mm_, D_, p_ = V("G"), V("Mm"), V("D"), V("p")
# |G| D (2/p) + |M| D (1/p^2) <= (2|G| + |M|) D / p, multiplied by p^2 > 0.
check("Proof of Lemma 10.2", "|G|D (2/p) + |M_nu|D (1/p^2) <= (2|G| + |M_nu|) D/p for p >= 1",
      le_for_all(2 * G_ * D_ * p_ + Mm_ * D_, (2 * G_ + Mm_) * D_ * p_, {"p": 1}))

# Proof of Lemma 10.5, step 2: for 0 <= rho < 2^L and U uniform on [0, 2^L), the laws of rho + U and
# of U differ by rho/2^L in total variation.
ok = True
for L in range(1, 8):
    N = 2 ** L
    for rho in range(N):
        a = {x: Fraction(1, N) for x in range(rho, rho + N)}
        b = {x: Fraction(1, N) for x in range(N)}
        tv = sum(abs(a.get(x, 0) - b.get(x, 0)) for x in set(a) | set(b)) / 2
        ok &= tv == Fraction(rho, N)
check("Proof of Lemma 10.5", "the two laws of y differ by rho/2^(L_omega)", ok, "exact, L = 1..7, all rho < 2^L")
lp_, W_ = V("lp"), V("W")
Lw = 2 * lp_ + 2 * W_ ** 4 + 8
check("Proof of Lemma 10.5", "2 l_p + 4 - L_omega = -2W^4 - 4 <= -2W^4",
      (2 * lp_ + 4 - Lw - (-2 * W_ ** 4 - 4)).t == {})


# Proof of Lemma 10.7.
Wv = V("W")
check("Proof of Lemma 10.7", "2W^(4 j_p) >= 2W^4 + 2 for W >= 32 and j_p >= 6 (at j_p = 6; larger j_p only increase it)",
      le_for_all(2 * Wv ** 4 + 2, 2 * Wv ** 24, {"W": 32}))
x = V("x")  # x = 2^(2W^4) >= 1, and p >= 4x
check("Proof of Lemma 10.7", "1/p and 2/(p-1) are at most 2^(-2W^4) when p >= 2^(2W^4+2)",
      le_for_all(x, 4 * x, {"x": 1}) and le_for_all(2 * x, 4 * x - 1, {"x": 1}))
check("Proof of Lemma 10.7", "5/(p_min - 1) <= 3 * 2^(-2W^4)", le_for_all(5 * x, 3 * (4 * x - 1), {"x": 1}))
# The draws counted by F_*: each sum is at most the corresponding term of F_*.
s_, nc_ = V("s"), V("ncol")
check("Proof of Lemma 10.7", "a level: 12 + 8s + 6s + 3 + 4s <= 2^12 (1 + s + n^col), s = |z_1| + |z_2|",
      le_for_all(12 + 8 * s_ + 6 * s_ + 3 + 4 * s_, 2 ** 12 * (1 + s_ + nc_), {"s": 0, "ncol": 0}))
Lv, Dv = V("L"), V("D")
node = Lv * Dv * (4 * G_ + 2 * Mm_) + 3 * G_ * Mm_ + 2 * Lv * G_ * Mm_ * Dv ** 2 + 3 * Mm_ * Dv
check("Proof of Lemma 10.7", "a node: LD(4|G|+2|M|) + 3Z + 2L|G||M|D^2 + 3|M|D <= 2^12 L (1+|G|D)(3+|M|D)",
      le_for_all(node, 2 ** 12 * Lv * (1 + G_ * Dv) * (3 + Mm_ * Dv), {"L": 1, "D": 1, "G": 1, "Mm": 1}))
wB_, Am_, nt_, M_ = V("wB"), V("Am"), V("ntrk"), V("M")
gc = 2 * wB_ + 3 * wB_ + 2 * nt_ * M_ ** 2 + Am_ * M_ ** 2 + wB_ + Am_ * M_ ** 2
check("Proof of Lemma 10.7", "the garbled circuit: 2w_B + 3w_B + 2n_trk M^2 + 2A_m M^2 + w_B <= 2^12 (1+w_B+A_m+n_trk) M^2",
      le_for_all(gc, 2 ** 12 * (1 + wB_ + Am_ + nt_) * M_ ** 2, {"M": 1, "wB": 0, "Am": 0, "ntrk": 0}))
K_, F_, k6 = V("K"), V("F"), V("k")
# 6k <= K: write K = 6k + t with t >= 0.
Ksub = 6 * k6 + V("t")
total = (2 + 2 * Ksub) * F_ + 2 * F_ + 2 * F_ + 6 * k6 + Ksub
check("Proof of Lemma 10.7", "(2+2K)F + 2F + 2F + 6k + K <= (6+2K)F + 2K when 6k <= K",
      le_for_all(total, (6 + 2 * Ksub) * F_ + 2 * Ksub, {"k": 0, "t": 0, "F": 0}))
check("Proof of Lemma 10.7", "(6+2K)F + 2K <= 32(1+K)(1+F) for K, F >= 0",
      le_for_all((6 + 2 * K_) * F_ + 2 * K_, 32 * (1 + K_) * (1 + F_), {"K": 0, "F": 0}))


# Small circuits over the basis of Definition 3.1 (AND, OR, NOT), counted in gates.
def run(circ, inputs):
    val = dict(inputs)
    for name, op, args in circ:
        a = [val[x] for x in args]
        val[name] = (a[0] & a[1]) if op == "AND" else (a[0] | a[1]) if op == "OR" else 1 - a[0]
    return val


def xor_gates(a, b, tag):
    return [(tag + "o", "OR", (a, b)), (tag + "a", "AND", (a, b)), (tag + "n", "NOT", (tag + "a",)),
            (tag, "AND", (tag + "o", tag + "n"))]


xor = xor_gates("a", "b", "x")
ok = all(run(xor, {"a": a, "b": b})["x"] == a ^ b for a in (0, 1) for b in (0, 1))
check("Proof of Lemma 10.7", "an XOR of two bits takes four gates", ok and len(xor) == 4, len(xor))
fa = xor_gates("a", "b", "p") + xor_gates("p", "c", "s") + [("g", "AND", ("c", "p")), ("cout", "OR", ("pa", "g"))]
ok = all((run(fa, {"a": a, "b": b, "c": c})["s"], run(fa, {"a": a, "b": b, "c": c})["cout"]) == ((a + b + c) % 2, (a + b + c) // 2)
         for a in (0, 1) for b in (0, 1) for c in (0, 1))
check("Proof of Lemma 10.7", "a full adder takes at most eleven gates", ok and len(fa) <= 11, len(fa))
em = [("f12", "AND", ("f1", "f2")), ("f", "AND", ("f12", "f3"))] + xor_gates("f", "e1", "u") + xor_gates("u", "e2", "v") \
    + xor_gates("v", "e3", "w")
ok = all(run(em, dict(zip(("f1", "f2", "f3", "e1", "e2", "e3"), bits)))["w"]
         == (bits[0] & bits[1] & bits[2]) ^ bits[3] ^ bits[4] ^ bits[5] for bits in itertools.product((0, 1), repeat=6))
check("Proof of Lemma 10.7, step 1", "an emitted bit from three factors and three edge bits takes at most 14 gates",
      ok and len(em) <= 14, len(em))

# Step 2: adding h words of L_y bits modulo 2^(L_y) with h - 1 rows of L_y full adders.
random.seed(10)
ok = True
for h in range(1, 7):
    for Ly in range(1, 7):
        for _ in range(20):
            words = [random.randrange(2 ** Ly) for _ in range(h)]
            acc, adders = words[0], 0
            for wd in words[1:]:
                cin, out = 0, 0
                for i in range(Ly):
                    a, b = (acc >> i) & 1, (wd >> i) & 1
                    v = run(fa, {"a": a, "b": b, "c": cin})
                    out |= v["s"] << i
                    cin = v["cout"]
                    adders += 1
                acc = out
            ok &= acc == sum(words) % 2 ** Ly and 11 * adders <= 11 * h * Ly
check("Proof of Lemma 10.7, step 2", "h words of L_y bits are added by at most 11 h L_y gates", ok,
      "full-adder rows simulated, h = 1..6, L_y = 1..6")


# Step 2: g^y / g^rho by repeated squaring, at most 2 L_y + 2 group operations (multiplicative group mod a prime).
def power_ops(g, y, Ly, P):
    ops = 0
    acc = 1
    for i in reversed(range(Ly)):
        acc = acc * acc % P
        ops += 1
        prod = acc * g % P
        ops += 1
        acc = prod if (y >> i) & 1 else acc  # a multiplexer, not a group operation
    return acc, ops


ok = True
P = 1000003
for Ly in range(1, 12):
    for _ in range(30):
        y, rho = random.randrange(2 ** Ly), random.randrange(2 ** Ly)
        gy, ops = power_ops(2, y, Ly, P)
        g_rho = pow(2, rho, P)
        res = gy * pow(g_rho, P - 2, P) % P
        ops += 2  # one inversion and one multiplication
        ok &= res == pow(2, (y - rho) % (P - 1), P) and ops <= 2 * Ly + 2
check("Proof of Lemma 10.7, step 2", "[y]/[rho] by repeated squaring takes at most 2 L_y + 2 group operations", ok,
      "simulated modulo 1000003, L_y = 1..11")

# Step 3: U_0 N and eps + zeta from fewer than l^2 fair bits; their product by fewer than 3 l^2 gates
# (one AND and one XOR, 1 + 4 gates, for each of the (l-1)(l-2)/2 entries above the diagonal).
l_ = V("l")
check("Proof of Lemma 10.7, step 3", "(l-1)(l-2)/2 + (l-2) < l^2 fair bits", le_for_all(
    (l_ - 1) * (l_ - 2) * Fraction(1, 2) + l_ - 2 + 1, l_ ** 2, {"l": 1}))
check("Proof of Lemma 10.7, step 3", "5 (l-1)(l-2)/2 < 3 l^2 gates", le_for_all(
    5 * (l_ - 1) * (l_ - 2) * Fraction(1, 2) + 1, 3 * l_ ** 2, {"l": 1}))
ok = True
for l in range(2, 9):
    for _ in range(20):
        T = [[1 if i == j else (random.randrange(2) if j > i else 0) for j in range(l - 1)] for i in range(l - 1)]
        v = [random.randrange(2) for _ in range(l - 1)]
        gates = 0
        out = []
        for i in range(l - 1):
            acc = v[i]
            for j in range(i + 1, l - 1):
                acc ^= T[i][j] & v[j]
                gates += 5
            out.append(acc)
        want = [sum(T[i][j] * v[j] for j in range(l - 1)) % 2 for i in range(l - 1)]
        ok &= out == want and gates < 3 * l * l
check("Proof of Lemma 10.7, step 3", "the product of U_0 N and eps + zeta, simulated, uses fewer than 3 l^2 gates", ok,
      "l = 2..8")
nn_ = V("n")
check("Proof of Lemma 10.7, step 4", "n - 1 XORs of 4 gates for an entry with n emitted bits: 4(n-1) < 4n",
      le_for_all(4 * (nn_ - 1) + 1, 4 * nn_, {"n": 1}))


# The fair bits and the size of the simulator in the proof of Lemma 10.7, in the following reading of
# the four steps: inputs are the group description, the arrays of the other shares, the powers of the
# scalars, the fair bits and [B]_2; outputs are the emitted bits and the powers of the words omega, one
# port and one wire each; [B]_2 passes from input ports to output ports; every gate counts with at most
# two incoming wires (Definition 3.1); a multiplexer on l_2 bits takes 3 l_2 + 1 gates.
def sim_counts(h, l, Jloc, ntrk, lp, W4, l2, lG, N, M, bM):
    lm = 2 * lp + 1
    Am = ntrk * (65 * lm + 1)
    wB = 192 * lm
    NB = 2 * wB * lp
    Lw = 2 * lp + 2 * W4 + 8
    Ly = Lw + ceil_log2(h + 1)
    nf = Am * Ly
    Jl = (l - 1) * l
    J1 = Jl * (1 + Jloc)
    dh = h ** 3 - (h - 1) ** 3
    P0 = ntrk * (4 * lp + 1) + Am * Lw + nf * (l * l + Jl * (2 * J1 * dh - 1))
    te = nf * Jl * J1 * (h ** 3 + h * dh)
    per_entry = J1 * h ** 3 + h * J1 * dh
    outside = J1 * (h - 1) ** 3 + (h - 1) * J1 * dh
    entries = nf * Jl * M * M
    fair = (h - 1) * (N + NB) + M * M * (Am * Lw + nf * ((l - 1) * (l - 2) // 2 + (l - 2))
                                         + nf * Jl * (2 * J1 * dh - 1))
    gates = (14 * outside * entries
             + Am * M * M * (11 * h * Ly + Ly * (3 * l2 + 1))
             + nf * M * M * 3 * l * l
             + 4 * per_entry * entries)
    inputs = lG + (h - 1) * P0 * M * M + Am * l2 * M * M + fair + 2 * wB * l2
    outputs = te * M * M + Am * l2 * M * M + 2 * wB * l2
    size = inputs + 2 * outputs + 2 + 3 * gates
    display = lG + h * (N + NB + P0 * M * M) + 2 ** 6 * (te + nf * (h + l2 + l * l)) * M * M
    return fair, (h - 1) * (N + NB) + P0 * M * M, size, display, Am <= nf


random.seed(7)
ok_fair = ok_size = ok_am = True
worst = 0
for _ in range(3000):
    args = dict(h=random.randint(1, 30), l=random.randint(3, 40), Jloc=random.randint(0, 40),
                bM=random.choice((2, 4, 6, 8)), lp=random.randint(1, 40), W4=random.randint(1, 200),
                l2=random.randint(1, 400), lG=random.randint(1, 10 ** 4), N=random.randint(1, 10 ** 4),
                M=random.choice((2, 4, 8, 16)))
    args["ntrk"] = 1 + 4 * args["bM"]
    fair, fair_bound, size, display, am = sim_counts(**args)
    ok_fair &= fair < fair_bound
    ok_size &= size <= display
    ok_am &= am
    worst = max(worst, size / display)
check("Proof of Lemma 10.7", "the simulator draws fewer than (h-1)(n+N_B) + P_0 M^2 fair bits", ok_fair,
      "3000 random parameter sets")
check("Proof of Lemma 10.7", "A_m <= n_f", ok_am)
check("Proof of Lemma 10.7", "its size is at most l_Gamma + h(n+N_B+P_0 M^2) + 2^6 (t_e + n_f(h+l_2+l^2)) M^2", ok_size,
      f"3000 random parameter sets, largest size/bound {worst:.3f}")
check("Proof of Lemma 10.7", "2(L_y + 1) group operations per scalar", all(2 * Ly + 2 == 2 * (Ly + 1) for Ly in range(1, 100)))

# Text before Remark 10.8 and Remark 10.8: (1-theta)^(Y^5) <= 2^(-Y^4) once Y >= 1/theta.
ok = True
for qd in range(1, 6):
    th = Fraction(1, qd)
    for Y in range(max(1, qd), 6):
        ok &= (1 - th) ** (Y ** 5) <= Fraction(1, 2 ** (Y ** 4))
# In general (1-theta)^(Y^5) <= e^(-theta Y^5) <= e^(-Y^4) <= 2^(-Y^4), the last as e > 1 + 1 + 1/2 > 2.
e_lower = sum(Fraction(1, math.factorial(i)) for i in range(3))
check("Text before Remark 10.8", "(1-theta)^(Y^5) <= 2^(-Y^4) when Y >= 1/theta", ok and e_lower > 2,
      "exact for theta = 1/q, q <= 5, q <= Y <= 5; in general since e > 5/2")
ok_ac = True
for p in range(1, 31):
    for q in range(1, 31):
        cbar = Fraction(p, q)
        jb = int(1 / cbar) + 2
        for tau in (Fraction(1, 7), Fraction(1, 2), Fraction(1), Fraction(5)):
            b = int(1 / tau) + 2
            A = 4 * jb * b
            ok_ac &= jb * cbar > 1 and A * cbar > 8
check("Remark 10.8 and Lemma 11.7(4)", "A cbar = 4 b jbar cbar > 8", ok_ac, "cbar = p/q, p, q <= 30, four stretches")
ok = all(Y ** (Y - 2) <= 2 ** (Y * Y) for Y in range(2, 400))
check("Remark 10.8", "log q_FE(Y) <= e_* log Y <= Y^2 when Y >= 2 + e_* (Y^(Y-2) <= 2^(Y^2))", ok, "Y = 2..399")
Yv = V("Y")
check("Remark 10.8", "t + q_FE(Y) <= 2^Y + 2^(Y^2) <= 2^(Y^4): Y^2 + 1 <= Y^4 for Y >= 2",
      le_for_all(Yv ** 2 + 1, Yv ** 4, {"Y": 2}) and le_for_all(Yv, Yv ** 2, {"Y": 1}))
S_ = 1 + K_ + F_
check("Remark 10.8", "2K + 1 + 32(1+K)(1+F) <= 64 S^2 with S = 1 + K + F",
      le_for_all(2 * K_ + 1 + 32 * (1 + K_) * (1 + F_), 64 * S_ ** 2, {"K": 0, "F": 0}))
check("Remark 10.8", "64 S^2 <= (16S)^2 / 4, so 16S <= 2^(Y^2) gives 64 S^2 2^(-Y^4) <= 2^(2Y^2 - Y^4)",
      (64 * S_ ** 2 * 4 - (16 * S_) ** 2).t == {})
check("Remark 10.8", "2Y^2 - Y^4 <= -Y for Y >= 32 (indeed for Y >= 2)",
      le_for_all(2 * Yv ** 2 + Yv, Yv ** 4, {"Y": 2}))

finish()
