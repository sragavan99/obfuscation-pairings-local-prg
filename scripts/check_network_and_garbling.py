"""Checks the computed numbers of Section 5 of the paper, except Lemma 5.15: the bound after
Lemma 5.1; the counts of the network of Definition 5.2 and Theorem 5.3 (tracks, wires, edges,
degrees, use indices, keys, offsets), recounted by building the network for M = 2, 4, 8, 16, 32;
the size chain in the proof of Theorem 5.3(C); the constants of Lemma 5.7 on exact instances;
the column map and counts of Definition 5.10; the ranges of Lemma 5.13; the count of
Definition 5.14; and the counts of Lemma 5.21 and of the text after Definition 5.19, recounted
by enumeration on small sizes.
Run: python3 check_network_and_garbling.py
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
from collections import defaultdict, deque
import itertools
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

    def is_zero(self):
        return not self.t


def le_for_all(lhs, rhs, lows):
    """Exact sufficient test that lhs <= rhs whenever every variable x is at least lows[x]:
    after x -> lows[x] + x, the polynomial rhs - lhs has no negative coefficient."""
    d = (rhs - lhs).shift(lows)
    return all(v >= 0 for v in d.t.values())


def ceil_log2(x):
    """The least integer e >= 0 with 2^e >= x, for an integer x >= 1."""
    return (x - 1).bit_length()


# ---------------------------------------------------------------- Section 5.1
# Text after Lemma 5.1: sum_{v=1}^h (1-theta)^{v-1} = (1-(1-theta)^h)/theta <= min{h, 1/theta}.
ok_sum = ok_min = True
for q in range(1, 25):
    for p in range(1, q + 1):
        th = Fraction(p, q)
        for h in range(1, 41):
            s = sum((1 - th) ** (v - 1) for v in range(1, h + 1))
            ok_sum &= s == (1 - (1 - th) ** h) / th
            ok_min &= s <= min(h, 1 / th)
place = "Section 5.1, text after Lemma 5.1"
check(place, "sum_{v<=h} (1-theta)^(v-1) = (1-(1-theta)^h)/theta", ok_sum,
      "exact, all theta = p/q with 1 <= p <= q <= 24, 1 <= h <= 40")
check(place, "(1-(1-theta)^h)/theta <= min{h, 1/theta}", ok_min, "same range")


# ---------------------------------------------------------------- Definition 5.2, Theorem 5.3
def build_network(M):
    """The directed graph of Definition 5.2 on the wires (track number, position)."""
    logM = M.bit_length() - 1
    bM = 2 * logM
    n = M * M

    def up(beta, b):
        return 1 + 4 * beta + b

    def dn(beta, b):
        return 3 + 4 * beta + b

    tracks = {0: ("comp", None)}
    for beta in range(bM):
        for b in (0, 1):
            tracks[up(beta, b)] = ("up", beta)
            tracks[dn(beta, b)] = ("dn", beta)
    edges = []  # (source wire, target wire, use, rule)
    for z in range(n):
        for b in (0, 1):
            edges.append(((0, z), (up(0, b), z), b, "R0"))
            edges.append(((dn(0, b), z), (0, z), 0, "R0"))
    for beta in range(bM):
        for z0 in range(n):
            if (z0 >> beta) & 1:
                continue
            zz = (z0, z0 + (1 << beta))
            for b1, b2 in itertools.product((0, 1), repeat=2):
                edges.append(((up(beta, b1), zz[0]), (dn(beta, b2), zz[1]), 4 + b2, "R1"))
            if beta + 1 < bM:
                for b1, b2, b3, b4 in itertools.product((0, 1), repeat=4):
                    edges.append(((up(beta, b1), zz[b2]), (up(beta + 1, b3), zz[b4]), 2 * b4 + b3, "R2"))
                    edges.append(((dn(beta + 1, b3), zz[b4]), (dn(beta, b1), zz[b2]), 2 * b2 + b1, "R3"))
    return logM, bM, tracks, edges


def key(tracks, w):
    t, z = w
    kind, beta = tracks[t]
    if kind == "comp":
        return (z, 1, 0)
    mask = (1 << beta) - 1
    if kind == "dn":
        return (z & ~mask, 0, -beta)
    return (z | mask, 2, beta)


for M in (2, 4, 8, 16, 32):
    logM, bM, tracks, edges = build_network(M)
    n = M * M
    ntrk = 1 + 4 * bM
    tag = f"M = {M}"
    check("Definition 5.2", f"track numbers 0, 1+4beta+b, 3+4beta+b are the {ntrk} = 1+4b_M numbers 0..n_trk-1 ({tag})",
          sorted(tracks) == list(range(ntrk)), len(tracks))
    wires = [(t, z) for t in range(ntrk) for z in range(n)]
    check("Theorem 5.3(A5)", f"n_trk M^2 wires ({tag})", len(wires) == ntrk * n, len(wires))
    eset = set((a, b) for a, b, _, _ in edges)
    check("Theorem 5.3(A5)", f"(18 b_M - 12) M^2 candidate edges, all distinct ({tag})",
          len(edges) == len(eset) == (18 * bM - 12) * n, len(eset))
    cnt = defaultdict(int)
    for e in edges:
        cnt[e[3]] += 1
    check("Lemma 5.4, proof of (A5)",
          f"(R0) gives 4M^2, the turns 2 b_M M^2, ascents and descents 16(b_M-1)M^2 ({tag})",
          cnt["R0"] == 4 * n and cnt["R1"] == 2 * bM * n and cnt["R2"] + cnt["R3"] == 16 * (bM - 1) * n
          and 4 + 2 * bM + 16 * (bM - 1) == 18 * bM - 12,
          dict(cnt))
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    outuses = defaultdict(list)
    for a, b, u, _ in edges:
        outdeg[a] += 1
        indeg[b] += 1
        outuses[a].append(u)
    # Expected degrees, as listed in the proof of Lemma 5.4 (A2).
    ok_table = True
    for (t, z) in wires:
        kind, beta = tracks[t]
        if kind == "comp":
            ei, eo = 2, 2
        elif kind == "up":
            ei = 1 if beta == 0 else 4
            eo = (4 if beta + 1 < bM else 0) + (2 if not (z >> beta) & 1 else 0)
        else:
            ei = (4 if beta + 1 < bM else 0) + (2 if (z >> beta) & 1 else 0)
            eo = 1 if beta == 0 else 4
        ok_table &= indeg[(t, z)] == ei and outdeg[(t, z)] == eo
    check("Lemma 5.4, proof of (A2)", f"exact in- and out-degree of every wire as listed ({tag})", ok_table)
    mi, mo = max(indeg.values()), max(outdeg.values())
    check("Theorem 5.3(A2)", f"at most 6 candidate predecessors and 6 successors ({tag})", mi <= 6 and mo <= 6,
          f"max in {mi}, max out {mo}")
    ok_use = all(set(us) <= set(range(6)) and len(us) == len(set(us)) for us in outuses.values())
    check("Theorem 5.3(A3)", f"use indices in {{0,...,5}}, injective on the out-edges of every wire ({tag})", ok_use)
    ok_key = all(key(tracks, a) < key(tracks, b) for a, b, _, _ in edges)
    check("Theorem 5.3(A4)", f"key increases strictly along every candidate edge ({tag})", ok_key)
    # Independent acyclicity test (Kahn's algorithm).
    succ = defaultdict(list)
    ind = {w: 0 for w in wires}
    for a, b, _, _ in edges:
        succ[a].append(b)
        ind[b] += 1
    queue = deque(w for w in wires if ind[w] == 0)
    seen = 0
    while queue:
        w = queue.popleft()
        seen += 1
        for x in succ[w]:
            ind[x] -= 1
            if ind[x] == 0:
                queue.append(x)
    check("Theorem 5.3(A4)", f"the network is acyclic ({tag})", seen == len(wires))
    ok_a1 = True
    offsets = set()
    for (ta, za), (tb, zb), _, _ in edges:
        d = za ^ zb
        offsets.add(d)
        kind, beta = tracks[tb]
        if d != 0 and d & (d - 1):
            ok_a1 = False
        if kind == "comp" or (kind == "up" and beta == 0):
            ok_a1 &= d == 0
        elif kind == "up":
            ok_a1 &= d in (0, 1 << (beta - 1))
        else:
            ok_a1 &= d in (0, 1 << beta)
    check("Theorem 5.3(A1)", f"every edge keeps the position or flips the one bit named in (A1) ({tag})", ok_a1)
    want = {0} | {1 << beta for beta in range(bM)}
    check("Theorem 5.3(D)", f"the offsets are {{0, 2^0, ..., 2^(b_M-1)}}, 1 + b_M of them ({tag})",
          offsets == want and len(want) == 1 + bM, len(offsets))

# ---------------------------------------------------------------- Theorem 5.3(C)
# Proof of Theorem 5.3, (C): with nbar + n_gate + o <= tau (sizes count every port and gate) and
# sum_w dem(w) <= 2 n_gate + o (each gate has at most two arguments),
# dem(C) <= nbar + 2 + n_gate + o + sum_w dem(w) <= 6 tau + 2 <= 9 tau + 2 <= 16 tau.
nb, ng, o, s = (Poly.var(x) for x in ("nb", "ng", "o", "s"))
tau = nb + ng + o + s  # s >= 0 is the part of tau beyond nbar + n_gate + o
lhs = nb + 2 + ng + o + (2 * ng + o)
check("Proof of Theorem 5.3, (C)", "nbar + 2 + n_gate + o + (2 n_gate + o) <= 6 tau + 2 when nbar + n_gate + o <= tau",
      le_for_all(lhs, 6 * tau + 2, {}))
t = Poly.var("t")
check("Proof of Theorem 5.3, (C)", "6 tau + 2 <= 9 tau + 2 <= 16 tau for tau >= 1",
      le_for_all(6 * t + 2, 9 * t + 2, {"t": 1}) and le_for_all(9 * t + 2, 16 * t, {"t": 1}))

# ---------------------------------------------------------------- Lemma 5.5
# Proof of Lemma 5.5: for a wire with dem(w) > 2, start with two free out-ports and attach dem(w) - 2
# copy nodes, each using one free out-port and offering two; dem(w) free out-ports remain, and the
# circuit C' has exactly dem(C) nodes, each with at most two uses.
random.seed(55)
ok_nodes = ok_ports = True
for _ in range(2000):
    nbar = random.randint(0, 5)
    ngate = random.randint(0, 12)
    o = random.randint(1, 6)
    dems = [random.randint(0, 9) for _ in range(nbar + 2 + ngate)]
    nodes = nbar + 2 + ngate + o
    for d in dems:
        if d > 2:
            free = 2
            for _c in range(d - 2):
                free -= 1  # the new copy uses one free out-port
                free += 2  # and offers two
                nodes += 1
            ok_ports &= free == d
    demC = nbar + 2 + ngate + o + sum(max(0, d - 2) for d in dems)
    ok_nodes &= nodes == demC
check("Lemma 5.5", "C' has exactly dem(C) nodes", ok_nodes, "2000 random demand profiles")
check("Proof of Lemma 5.5", "after dem(w) - 2 copies a wire has exactly dem(w) free out-ports", ok_ports)

# ---------------------------------------------------------------- Lemma 5.7
# Exact instances: Y, w_G, n_G, M as in Definition 3.17 (lambda = n = 1, Y_0 = 32, d = 1 so k = 6),
# H = H_min, and a rational 0 < gamma < alpha (the lemma uses only gamma < alpha and 1/J_0 = gamma/2).


def least_pow2_root(x, r):
    """The least power of two w with w^r >= x."""
    w = 1
    while w ** r < x:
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


k = 6
cases_seen = set()
ok57 = {"a": True, "b": True, "c": True, "d": True, "e": True, "f": True}
ninst = 0
for tau_s in (Fraction(1), Fraction(1, 2), Fraction(2, 5), Fraction(1, 3)):
    b = int(1 / tau_s) + 2
    for jb in (2, 3):
        alpha = Fraction(1, b + 1)
        H = 16 * (1 + jb) * (1 + b) * (1 + k)
        for gamma in (alpha / 2, alpha / 7):
            for e in list(range(0, 60, 7)) + [8 * jb * (b + 1) * 7 + 30, 8 * jb * (b + 1) * 7 + 200,
                                              8 * jb * (b + 1) * 8 + 91]:
                for tf in (2 ** e, 2 ** e + 3, 3 ** max(1, e // 2)):
                    S = 32 + 1 + 1 + 32 + k + jb + b + int_root_ceil(tf, H)
                    Y = least_pow2_root(S, 1)
                    first = Y ** (4 * jb)
                    wG = max(first, least_pow2_root(16 * tf, 2 * b + 2))
                    cases_seen.add(wG == first)
                    nG = wG ** b
                    M = wG ** (b + 1)
                    ninst += 1
                    ok57["a"] &= M * M >= 16 * tf
                    ok57["b"] &= M * M <= 2 ** (2 * b + 6) * Y ** (8 * jb * (b + 1)) * tf
                    ok57["c"] &= M <= Y ** H
                    p, q = tau_s.numerator, tau_s.denominator
                    ok57["d"] &= nG ** (q + p) >= M ** q and M ** b == nG ** (b + 1)
                    gp, gq = gamma.numerator, gamma.denominator
                    ok57["e"] &= nG ** gq <= M ** (gq - gp)  # M n_G <= M^(2-gamma)
                    # M^(2-gamma) <= 2^(2b+6) Y^(8 jb (b+1)) tau^(1-gamma/2), raised to the power 2 gq
                    ok57["f"] &= M ** (2 * (2 * gq - gp)) <= (2 ** (2 * b + 6) * Y ** (8 * jb * (b + 1))) ** (2 * gq) * tf ** (2 * gq - gp)
rng = f"{ninst} exact instances, both cases of the proof"
check("Lemma 5.7", "both cases of the proof occur among the instances", cases_seen == {True, False}, rng)
check("Lemma 5.7", "4 sqrt(tau_f) <= M", ok57["a"], rng)
check("Lemma 5.7", "M <= 2^(b+3) Y^(4 jbar (b+1)) sqrt(tau_f)", ok57["b"], rng)
check("Lemma 5.7", "M <= Y^H", ok57["c"], rng)
check("Lemma 5.7", "n_G = M^(1-alpha) and M <= floor(n_G^(1+tau))", ok57["d"], rng)
check("Lemma 5.7", "M n_G <= M^(2-gamma)", ok57["e"], rng)
check("Lemma 5.7", "M^(2-gamma) <= 2^(2b+6) Y^(8 jbar (b+1)) tau_f^(1-1/J_0)", ok57["f"], rng)
# The constants in the second case: (2^(b+1))^2 * 16 = 2^(2b+6) and 2^(b+1) * 4 = 2^(b+3).
check("Proof of Lemma 5.7", "2^(b+1) (16 tau)^(1/2) = 2^(b+3) sqrt(tau) and (2^(b+3))^2 = 2^(2b+6)",
      all(2 ** (b + 1) * 4 == 2 ** (b + 3) and (2 ** (b + 3)) ** 2 == 2 ** (2 * b + 6) for b in range(2, 50)))

# ---------------------------------------------------------------- Lemma 5.9
# Proof of Lemma 5.9: for an offset that flips one row bit or one column bit,
# (iM + j) xor Delta = (i xor Delta_r) M + (j xor Delta_c).
ok = True
for M in (2, 4, 8, 16, 32):
    flips = [0] + [1 << t for t in range(M.bit_length() - 1)]
    offs = [(0, c) for c in flips] + [(r, 0) for r in flips[1:]]
    ok &= len(offs) == 1 + 2 * (M.bit_length() - 1)
    for (dr, dc) in offs:
        for i in range(M):
            for j in range(M):
                ok &= (i * M + j) ^ (dr * M + dc) == (i ^ dr) * M + (j ^ dc)
check("Proof of Lemma 5.9", "(iM + j) xor Delta = (i xor Delta_r) M + (j xor Delta_c) for the 1 + b_M offsets", ok,
      "all i, j < M, M = 2..32")

# ---------------------------------------------------------------- Definition 5.10
ok_col = ok_rows = True
for lm in range(1, 40):
    wB = 6 * 32 * lm
    cols = set()
    for use in range(6):
        for num in range(32):
            for lp in range(1, lm + 1):
                cols.add((32 * use + num) * lm + lp)
    ok_col &= len(cols) == 6 * 32 * lm and min(cols) == 1 and max(cols) == wB
    ok_col &= wB == 192 * lm
for q in range(1, 7):
    ok_rows &= 2 ** (q - 1) <= 32 and 2 ** q <= 64
check("Definition 5.10", "w_B = 6*32*l_m = 192 l_m, and col maps (use, num, l') one-to-one onto the w_B columns",
      ok_col, "l_m = 1..39, use in 0..5, num in 0..31")
check("Definition 5.10", "num < 32 and at most 64 colour tuples per gate (at most 6 inputs, Theorem 5.3(B1))", ok_rows)
ok_am = True
for lp in range(1, 30):
    lm = 2 * lp + 1
    ok_am &= lm == lp + lp + 1 and 4 * lp + 1 == 2 * (2 * lp) + 1
    ok_am &= lm + 64 * lm + 1 == 65 * lm + 1
check("Definition 5.10", "l_m = 2 l_p + 1 label bits, 4 l_p + 1 bits per wire, and l_m + 64 l_m + 1 = 65 l_m + 1 scalars per wire",
      ok_am, "A_m = n_trk (65 l_m + 1)")

# ---------------------------------------------------------------- Lemma 5.13
ok_rho = ok_bound = True
for lp in range(1, 60):
    rho_max = 1 + 6 * (2 * (2 ** lp - 1) ** 2)  # a bit plus six products of two vectors of 2 entries < 2^lp
    ok_rho &= rho_max < 2 ** (2 * lp + 4)
    ok_bound &= 1 + 12 * 2 ** (2 * lp) <= 2 ** (2 * lp + 4) and 2 * (2 ** lp - 1) ** 2 < 2 * 2 ** (2 * lp)
check("Proof of Lemma 5.13", "each product is below 2*2^(2 l_p), and 1 + 12*2^(2 l_p) <= 2^(2 l_p + 4)", ok_bound, "l_p = 1..59")
check("Lemma 5.13", "0 <= rho < 2^(2 l_p + 4)", ok_rho, "largest row 1 + 12 (2^l_p - 1)^2, l_p = 1..59")
lp_, W_ = Poly.var("lp"), Poly.var("W")
check("Proof of Lemma 5.13", "2 l_p + 4 <= L_omega = 2 l_p + 2 W^4 + 8",
      le_for_all(2 * lp_ + 4, 2 * lp_ + 2 * W_ ** 4 + 8, {}))
ok_y = True
for h in range(1, 300):
    for Lw in (1, 5, 17):
        Ly = Lw + ceil_log2(h + 1)
        ok_y &= (h + 1) * 2 ** Lw <= 2 ** Ly
        ok_y &= (2 ** Lw - 1) + h * (2 ** Lw - 1) < 2 ** Ly
check("Lemma 5.13", "y < (h+1) 2^(L_omega) <= 2^(L_y) with L_y = L_omega + ceil(log(h+1))", ok_y,
      "h = 1..299, rho < 2^L_omega, omega <= h(2^L_omega - 1)")

# ---------------------------------------------------------------- Definition 5.14
ok_j = True
for bM in (2, 4, 6):
    ntrk = 1 + 4 * bM
    for lp in (1, 2, 3):
        for Am, Lw in ((1, 1), (3, 2), (5, 4)):
            offsets = [0] + [1 << beta for beta in range(bM)]
            pairs = set()
            for off in offsets:
                for typ in range(ntrk * (4 * lp + 1)):
                    pairs.add(("wire", typ, off))
            for typ in range(Am * Lw):
                pairs.add(("word", typ, 0))
            ok_j &= len(pairs) == (1 + bM) * ntrk * (4 * lp + 1) + Am * Lw
check("Definition 5.14", "J_loc = (1 + b_M) n_trk (4 l_p + 1) + A_m L_omega type-and-offset pairs", ok_j,
      "enumerated, b_M in {2,4,6}, l_p in {1,2,3}")

# ---------------------------------------------------------------- Lemma 5.21 and the text after Definition 5.19
random.seed(5)
ok_terms = ok_sharev = ok_tree = ok_deg = ok_rec = ok_free = True
for l in (2, 3, 4):
    Jl = (l - 1) * l
    for Jloc in (0, 1, 2):
        J1 = Jl * (1 + Jloc)
        for h in (1, 2, 3):
            dh = h ** 3 - (h - 1) ** 3
            terms = list(itertools.product(range(1, l), range(1, l + 1), range(Jloc + 1),
                                           range(1, h + 1), range(1, h + 1), range(1, h + 1)))
            ok_terms &= len(terms) == J1 * h ** 3
            init = {tm: random.randrange(2) for tm in terms}
            adj = defaultdict(list)  # vertex -> list of edge ids
            ebit = {}
            nedges_total = 0
            for v in range(1, h + 1):
                listed = [tm for tm in terms if v in tm[3:]]
                ok_sharev &= len(listed) == J1 * dh
                c = len(listed)
                edges_v = []
                for i, tm in enumerate(listed):
                    edges_v.append((("term", tm), ("conn", v, i)))
                for i in range(c - 1):
                    edges_v.append((("conn", v, i), ("conn", v, i + 1)))
                ok_tree &= len(edges_v) == 2 * J1 * dh - 1
                for a, b in edges_v:
                    eid = (v, nedges_total)
                    nedges_total += 1
                    ebit[eid] = random.randrange(2)
                    adj[a].append(eid)
                    adj[b].append(eid)
            ok_deg &= all(len(es) <= 3 for es in adj.values())
            # Each term is in the tree of each distinct share of its triple, so it has
            # len(set(triple)) <= 3 edges; a connector has at most 3.
            ok_deg &= all(len(adj[("term", tm)]) == len(set(tm[3:])) for tm in terms)
            vertices = [("term", tm) for tm in terms] + [x for x in adj if x[0] == "conn"]
            ok_terms &= len(vertices) == J1 * h ** 3 + h * J1 * dh
            total = 0
            for x in vertices:
                chi = init[x[1]] if x[0] == "term" else 0
                for eid in adj[x]:
                    chi ^= ebit[eid]
                total ^= chi
            want = 0
            for tm in terms:
                want ^= init[tm]
            ok_rec &= total == want
    free = (l - 1) * (l - 2) // 2 + (l - 2)
    ok_free &= len([(i, j) for i in range(1, l) for j in range(i + 1, l)]) + (l - 2) == free and free < l * l
check("Proof of Lemma 5.21", "an entry has (l-1) l (1+J_loc) h^3 = J' h^3 terms, and J' h^3 + h J'(h^3-(h-1)^3) vertices",
      ok_terms, "enumerated, l in {2,3,4}, J_loc in {0,1,2}, h in {1,2,3}")
check("Proof of Lemma 5.21", "J'(h^3-(h-1)^3) terms have a triple containing a given share v", ok_sharev, "same range")
check("Proof of Lemma 5.21", "the tree of a share has 2J'(h^3-(h-1)^3) - 1 edges", ok_tree, "same range")
check("Text after Definition 5.19", "a term has at most three incident edges, one per distinct share of its triple; a connector at most three",
      ok_deg, "so an emitted bit reads at most 3 factors + 3 edges = 6 output-matrix bits")
check("Lemma 5.20", "the XOR of the emitted bits of an entry is the XOR of the initial bits", ok_rec, "random bits, same range")
check("Proof of Lemma 5.21", "free entries of U_0 and zeta: (l-1)(l-2)/2 + l - 2 < l^2", ok_free, "l = 2, 3, 4 enumerated")
L = Poly.var("l")
check("Proof of Lemma 5.21", "(l-1)(l-2)/2 + l - 2 < l^2 for every l >= 1",
      le_for_all((L - 1) * (L - 2) * Fraction(1, 2) + L - 2 + 1, L * L, {"l": 1}))
finish()
