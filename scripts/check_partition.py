"""Checks the constants of Lemma 6.8 (the partition of Definition 6.7 into matchings whose cross
pairs are exceptional) and of Lemma 6.9 (lists), and rebuilds the partition for small grids to
check properties (P1), (P2), (P3) and (P5) and the identity of Lemma 6.9 by direct count.

All comparisons are exact. A bound with a fractional power of B, such as |E| <= 2 B^(2-1/128),
is compared after raising both sides to an integer power.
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

L68 = "Lemma 6.8"

# ---------------------------------------------------------------------------
# Constants in the statement and proof of Lemma 6.8.
# ---------------------------------------------------------------------------
# Hoeffding's inequality for |u| ~ Bin(s_B, 1/2): Pr[|u| <= s_B/2 - eps s_B] <= exp(-2 eps^2 s_B).
check(L68 + ", proof of (P3)", "eps = 1/16 gives the band [7s_B/16, 9s_B/16] and the exponent s_B/128",
      F(1, 2) - F(1, 16) == F(7, 16) and F(1, 2) + F(1, 16) == F(9, 16) and 2 * F(1, 16) ** 2 == F(1, 128))
# e^-1 < 1/2: e > 1 + 1 + 1/2 (a partial sum of the series of e).
check(L68 + ", proof of (P3)", "e^-1 < 1/2, so e^(-s_B/128) <= 2^(-s_B/128) and |E| <= 2B^(2-1/128)",
      1 + 1 + F(1, 2) > 2)
check(L68 + ", (P2) and its proof", "3q/4 <= 27 s_B/64 for q <= 9 s_B/16", F(3, 4) * F(9, 16) == F(27, 64))
check(L68 + ", proof of (P2)", "27 s_B/64 < 7 s_B/16 for s_B >= 1", F(27, 64) < F(7, 16))
check(L68 + ", proof of (P3)", "(3 (4/3)^4)^2 <= 2^7", (3 * F(4, 3) ** 4) ** 2 <= 2 ** 7, float((3 * F(4, 3) ** 4) ** 2))
# sum_{j<q/4} C(q,j) <= sum_j C(q,j) 3^(q/4-j) = 3^(q/4) (4/3)^q <= 2^(7q/8): checked with integers after
# raising to the 8th power, for every q up to 1500.
ok = True
for q in range(1, 1501):
    s = sum(math.comb(q, j) for j in range(q + 1) if 4 * j < q)
    # s^4 <= 3^q (4/3)^(4q)  <=>  s^4 3^(3q) <= 4^(4q);   3^(2q) (4/3)^(8q) <= 2^(7q)  <=>  4^(8q) <= 2^(7q) 3^(6q)
    ok &= s ** 4 * 3 ** (3 * q) <= 4 ** (4 * q) and 4 ** (8 * q) <= 2 ** (7 * q) * 3 ** (6 * q) and s ** 8 <= 2 ** (7 * q)
check(L68 + ", proof of (P3)", "sum_{j<q/4} C(q,j) <= 3^(q/4)(4/3)^q <= 2^(7q/8)", ok, "q = 1..1500")
check(L68 + ", proof of (P3)", "2^(-q/8) <= 2^(-7s_B/128) for q >= 7s_B/16", F(7, 16) / 8 == F(7, 128))
check(L68 + ", proof of (P3)", "2^(s_B) 2^(-7s_B/128) sum_q C(s_B,q) = B^(2-7/128)",
      all(2 ** s * sum(math.comb(s, q) for q in range(s + 1)) == 2 ** (2 * s) for s in range(0, 200)))
check(L68 + ", proof of (P5)", "eps = 5/64 gives the weight 27 s_B/64 and the exponent 25 s_B/2048",
      F(1, 2) - F(5, 64) == F(27, 64) and 2 * F(5, 64) ** 2 == F(25, 2048))
# ln 2 = 2 atanh(1/3) <= 2 (1/3 + (1/3)^3/3 * 1/(1 - 1/9)) = 25/36, which is below 25/32.
ln2_upper = 2 * (F(1, 3) + F(1, 27) / 3 * F(9, 8))
check(L68 + ", proof of (P5)", "ln 2 < 25/32", ln2_upper < F(25, 32), f"ln 2 <= {ln2_upper} = {float(ln2_upper):.4f}")
check(L68 + ", proof of (P5)", "e^(-25/2048) <= 2^(-1/64), which is 25/2048 >= (ln 2)/64, that is ln 2 <= 25/32",
      F(25, 2048) * 64 == F(25, 32) and ln2_upper <= F(25, 32))


# ---------------------------------------------------------------------------
# The partition P(B, r) of Definition 6.7, built for small B = 2^s.
# ---------------------------------------------------------------------------
def popcount(x):
    return bin(x).count("1")


def colouring(q):
    """Greedy colouring of {0,1}^q in increasing order: least colour not used by an earlier word at
    Hamming distance less than q/4."""
    col = {}
    for w in range(2 ** q):
        used = {col[v] for v in col if 4 * popcount(v ^ w) < q}
        c = 0
        while c in used:
            c += 1
        col[w] = c
    return col


def compress(x, u):
    """The restriction of x to the support of u, as a word of |u| bits."""
    out, pos = 0, 0
    b = 0
    while u >> b:
        if (u >> b) & 1:
            out |= ((x >> b) & 1) << pos
            pos += 1
        b += 1
    return out


def partition(s, r, cols):
    B = 2 ** s
    exc = set()
    groups = {}
    for x in range(B):
        for y in range(B):
            u = x ^ y
            q = popcount(u)
            if 16 * q < 7 * s or 16 * q > 9 * s:
                exc.add((x, y))
                continue
            cls = (u, x & ~u)                      # same x xor y, x agrees outside the support of u
            colour = cols[q][compress(x, u)]
            groups.setdefault((cls, colour), []).append((x, y))
    matchings = []
    for key in sorted(groups):
        cells = sorted(groups[key])
        for i in range(0, len(cells), r):
            matchings.append(cells[i:i + r])
    return B, exc, matchings


cols = {q: colouring(q) for q in range(0, 9)}
# Colour count: a class with |u| = q uses at most sum_{j<q/4} C(q,j) colours.
check(L68 + ", proof of (P3)", "the greedy colouring of {0,1}^q uses at most sum_{j<q/4} C(q,j) colours",
      all(len(set(cols[q].values())) <= max(1, sum(math.comb(q, j) for j in range(q + 1) if 4 * j < q))
          for q in range(0, 9)), "q = 0..8")

ok1 = ok2 = ok3 = ok5 = ok9 = True
cases = 0
for s in range(1, 9):
    for r in ([1, 2, 3, 4, 8] if s <= 7 else [4]):
        B, E, Mf = partition(s, r, cols)
        cases += 1
        # (P1): disjoint union; distinct rows and columns in each matching; at most r cells.
        cells = [c for mt in Mf for c in mt]
        ok1 &= len(cells) == len(set(cells)) and set(cells).isdisjoint(E) and len(cells) + len(E) == B * B
        ok1 &= all(len(mt) <= r and len({x for x, _ in mt}) == len(mt) == len({y for _, y in mt}) for mt in Mf)
        # (P2) and (P5): cross pairs are exceptional, at distance <= (3/4)|x xor y| <= 27 s/64.
        Eplus = set()
        for mt in Mf:
            for (x, y) in mt:
                for (x2, y2) in mt:
                    if (x, y) == (x2, y2):
                        continue
                    d = popcount(x2 ^ y)
                    ok2 &= d == popcount(x ^ y2) and 4 * d <= 3 * popcount(x ^ y) and 64 * d <= 27 * s
                    ok2 &= (x2, y) in E and (x, y2) in E
                    Eplus.add((x2, y))
        # (P3): |E| <= 2 B^(2-1/128), |M| <= B^(2-7/128) + B^2/r, sum |M|(|M|-1) <= (r-1) B^2.
        ok3 &= len(E) ** 128 <= 2 ** 128 * B ** 255
        extra = F(len(Mf)) - F(B * B, r)
        ok3 &= extra <= 0 or extra ** 128 <= B ** 249
        pairs = sum(len(mt) * (len(mt) - 1) for mt in Mf)
        ok3 &= pairs <= (r - 1) * B * B
        # (P5): E+ inside E and |E+| <= B^(2-1/64).
        ok5 &= Eplus <= E and len(Eplus) ** 64 <= B ** 127
        # Lemma 6.9: the lists L(x', y) have total length sum |M|(|M|-1), and E+ is the set of
        # exceptional cells with nonempty lists.
        lists = {}
        for mt in Mf:
            for (x, y) in mt:
                for (x2, y2) in mt:
                    if (x, y) != (x2, y2):
                        lists.setdefault((x2, y), set()).add(y2)
        ok9 &= sum(len(v) for v in lists.values()) == pairs and set(lists) == Eplus
check(L68 + ", (P1)", "the partition of [B]^2 into E and matchings of at most r cells in distinct rows and columns",
      ok1, f"B = 2^s, s = 1..8, {cases} cases")
check(L68 + ", (P2)", "cross pairs (x',y) have |x' xor y| = |x xor y'| <= (3/4)|x xor y| <= 27 s_B/64 and are exceptional",
      ok2, f"{cases} cases")
check(L68 + ", (P3)", "|E| <= 2B^(2-1/128), |M| <= B^(2-7/128) + B^2/r, sum |M|(|M|-1) <= (r-1)B^2", ok3, f"{cases} cases")
check(L68 + ", (P5)", "E+ is inside E and |E+| <= B^(2-1/64)", ok5, f"{cases} cases")
check("Lemma 6.9", "sum over E of |L(x,y)| equals sum |M|(|M|-1), and E+ is the set of cells with nonempty lists",
      ok9, f"{cases} cases")

finish()
