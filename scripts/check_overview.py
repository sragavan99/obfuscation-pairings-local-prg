"""Checks the worked example of Section 2.3, the matching drawn in Figure 2, and the exponents of the
rough count in Section 2.3 (with its consequence gamma <= 2^(1-k) in Section 13).

The worked example is recomputed from the rules of Section 2.3: rows are grouped by a shared
address, a matching stores the sum of the remainders of its cells, and equation (5) writes each
cell of the matching as its column factor times the stored sum minus the cross terms. Polynomials
in the seed bits are kept exactly, with integer coefficients, as maps from monomials to coefficients.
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


import itertools
from fractions import Fraction as F

EX = "Section 2.3, 'A worked example'"

# ---------------------------------------------------------------------------
# Polynomials over the integers in the variables s(j, a) = sigma_j(a), bit a of seed j.
# A monomial is a sorted tuple of variables (repetition allowed, so no identity x^2 = x is used).
# ---------------------------------------------------------------------------
def var(j, a):
    return {((j, a),): 1}


def const(c):
    return {(): c} if c else {}


def add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def neg(p):
    return {m: -c for m, c in p.items()}


def mul(*ps):
    out = const(1)
    for p in ps:
        new = {}
        for m1, c1 in out.items():
            for m2, c2 in p.items():
                m = tuple(sorted(m1 + m2))
                new[m] = new.get(m, 0) + c1 * c2
        out = {m: c for m, c in new.items() if c}
    return out


def evaluate(p, bits):
    total = 0
    for m, c in p.items():
        t = c
        for v in m:
            t *= bits[v]
        total += t
    return total


# ---------------------------------------------------------------------------
# The data of the example: M = 4 seeds of m = 7 bits, k = 3, rows i = 1..4 read the addresses
# (1,2,4), (1,2,5), (1,3,6), (1,3,7).
# ---------------------------------------------------------------------------
M, m, k = 4, 7, 3
addr = {1: (1, 2, 4), 2: (1, 2, 5), 3: (1, 3, 6), 4: (1, 3, 7)}


def S(i, j):
    """The output S(i, j): the product of the k bits of seed j that row i reads."""
    return mul(*[var(j, a) for a in addr[i]])


def is_matching(cells):
    rows = [c[0] for c in cells]
    cols = [c[1] for c in cells]
    return len(set(rows)) == len(rows) and len(set(cols)) == len(cols)


# Round 1. All four rows read address 1 first: one row group, column factor sigma_j(1).
check(EX, "all four rows read address 1 first, so they form one row group",
      len({addr[i][0] for i in addr}) == 1)


def P1(i, j):
    """Remainder after the column factor: the product of the other k-1 bits that row i reads."""
    return mul(*[var(j, a) for a in addr[i][1:]])


Mcal = [(1, 1), (2, 2), (3, 3), (4, 4)]
check(EX, "the diagonal M = {(1,1),(2,2),(3,3),(4,4)} is a matching", is_matching(Mcal))
Sigma_M = add(*[P1(i, j) for (i, j) in Mcal])
printed_Sigma_M = add(mul(var(1, 2), var(1, 4)), mul(var(2, 2), var(2, 5)),
                      mul(var(3, 3), var(3, 6)), mul(var(4, 3), var(4, 7)))
check(EX, "Sigma_M = s1(2)s1(4) + s2(2)s2(5) + s3(3)s3(6) + s4(3)s4(7)", Sigma_M == printed_Sigma_M)

# Equation (5) for the cell (1,1): S(1,1) = s1(1) Sigma_M - sum over the other cells (i',j') of s1(1) P(i',j').
a = addr[1][0]
cross = [mul(var(1, a), P1(i2, j2)) for (i2, j2) in Mcal if (i2, j2) != (1, 1)]
eq5 = add(mul(var(1, a), Sigma_M), *[neg(c) for c in cross])
printed_round1 = add(mul(var(1, 1), printed_Sigma_M),
                     neg(mul(var(1, 1), var(2, 2), var(2, 5))),
                     neg(mul(var(1, 1), var(3, 3), var(3, 6))),
                     neg(mul(var(1, 1), var(4, 3), var(4, 7))))
check(EX, "the first display for S(1,1) is equation (5) and equals S(1,1) = s1(1)s1(2)s1(4)",
      eq5 == printed_round1 == S(1, 1))


# The cross terms are the cells (2,2), (3,3), (4,4) of the 4x4 matrix T(i,j) = s1(1) s_j(a2(i)) s_j(a3(i)).
def T(i, j):
    return mul(var(1, 1), var(j, addr[i][1]), var(j, addr[i][2]))


check(EX, "the three cross terms are the cells (2,2), (3,3), (4,4) of the matrix s1(1) s_j(a2(i)) s_j(a3(i))",
      cross == [T(2, 2), T(3, 3), T(4, 4)])

# Round 2. Rows grouped by their second address: rows 1,2 (address 2) and rows 3,4 (address 3).
groups = {}
for i in addr:
    groups.setdefault(addr[i][1], []).append(i)
check(EX, "round 2 groups rows 1,2 (address 2) and rows 3,4 (address 3)", groups == {2: [1, 2], 3: [3, 4]})


def P2(i, j):
    """Remainder of T(i, j) after the round-2 column factor s_j(a2(i))."""
    return mul(var(1, 1), var(j, addr[i][2]))


M1 = [(1, 4), (2, 2)]   # M'
M2 = [(3, 3), (4, 4)]   # M''
check(EX, "M' = {(1,4),(2,2)} and M'' = {(3,3),(4,4)} are matchings inside the two row groups",
      is_matching(M1) and is_matching(M2) and all(i in groups[2] for i, _ in M1) and all(i in groups[3] for i, _ in M2))
Sigma_M1 = add(*[P2(i, j) for (i, j) in M1])
Sigma_M2 = add(*[P2(i, j) for (i, j) in M2])
check(EX, "Sigma_M' = s1(1)s4(4) + s1(1)s2(5)",
      Sigma_M1 == add(mul(var(1, 1), var(4, 4)), mul(var(1, 1), var(2, 5))))
check(EX, "Sigma_M'' = s1(1)s3(6) + s1(1)s4(7)",
      Sigma_M2 == add(mul(var(1, 1), var(3, 6)), mul(var(1, 1), var(4, 7))))


def eq5_round2(i, j, match, Sigma):
    """Equation (5) at round 2 for the cell (i, j) of the matrix T."""
    a2 = addr[i][1]
    rest = [mul(var(j, a2), P2(i2, j2)) for (i2, j2) in match if (i2, j2) != (i, j)]
    return add(mul(var(j, a2), Sigma), *[neg(r) for r in rest]), rest


ok = True
leftover = []
for (i, j), match, Sig in [((2, 2), M1, Sigma_M1), ((3, 3), M2, Sigma_M2), ((4, 4), M2, Sigma_M2)]:
    expr, rest = eq5_round2(i, j, match, Sig)
    ok &= expr == T(i, j)
    leftover += rest
check(EX, "equation (5) at round 2 rewrites each of the three cross terms exactly", ok)

# The final display, term by term: (sign, seed bit, stored number).
zeta1 = mul(var(1, 1), var(2, 2))
zeta2 = mul(var(1, 1), var(3, 3))
zeta3 = mul(var(1, 1), var(4, 3))
stored = {"Sigma_M": Sigma_M, "Sigma_M'": Sigma_M1, "Sigma_M''": Sigma_M2,
          "zeta_1": zeta1, "zeta_2": zeta2, "zeta_3": zeta3}
final_terms = [(+1, (1, 1), "Sigma_M"), (-1, (2, 2), "Sigma_M'"), (+1, (4, 4), "zeta_1"),
               (-1, (3, 3), "Sigma_M''"), (+1, (4, 7), "zeta_2"), (-1, (4, 3), "Sigma_M''"),
               (+1, (3, 6), "zeta_3")]
final = add(*[mul(const(sg), var(*bit), stored[name]) for sg, bit, name in final_terms])
check(EX, "the final display for S(1,1) equals s1(1)s1(2)s1(4) as a polynomial identity", final == S(1, 1))
# The same identity on 0/1 values, evaluating each displayed term separately (no simplification).
used = sorted({bit for _, bit, _ in final_terms} | {v for p in stored.values() for mono in p for v in mono})
allok = True
for vals in itertools.product((0, 1), repeat=len(used)):
    bits = dict(zip(used, vals))
    rhs = sum(sg * bits[bit] * evaluate(stored[name], bits) for sg, bit, name in final_terms)
    allok &= rhs == evaluate(S(1, 1), bits)
check(EX, "the final display equals S(1,1) on every 0/1 assignment of the seed bits it involves",
      allok, f"{len(used)} bits, {2 ** len(used)} assignments")
check(EX, "every term is a seed bit times one of the six stored numbers",
      len(stored) == 6 and all(name in stored for _, _, name in final_terms) and len(final_terms) == 7)
# The final multipliers zeta are the cross terms left after round 2, each a product of k-1 = 2 bits
# times a single bit of one seed: every list has a single seed.
lists = {}
for sg, (j, a3), name in final_terms:
    if name.startswith("zeta"):
        lists.setdefault(name, set()).add(j)
check(EX, "the stored multipliers are zeta_1 = s1(1)s2(2), zeta_2 = s1(1)s3(3), zeta_3 = s1(1)s4(3), each on a list of a single seed",
      sorted(leftover, key=str) == sorted([mul(var(2, 2), P2(1, 4)), mul(var(3, 3), P2(4, 4)), mul(var(4, 3), P2(3, 3))], key=str)
      and all(len(s) == 1 for s in lists.values()) and len(lists) == 3)

# ---------------------------------------------------------------------------
# Figure 2: the matching M (black) and its cross pairs (gray), as drawn.
# ---------------------------------------------------------------------------
FIG = "Figure 2 caption"
drawn_matching = {(1, 2), (3, 5), (6, 7), (8, 4)}
drawn_gray = {(1, 4), (1, 5), (1, 7), (3, 2), (3, 4), (3, 7), (6, 2), (6, 4), (6, 5), (8, 2), (8, 5), (8, 7)}
check(FIG, "the four cells of M lie in distinct rows and distinct columns of the 8x8 grid",
      len(drawn_matching) == 4 and is_matching(sorted(drawn_matching))
      and all(1 <= r <= 8 and 1 <= c <= 8 for r, c in drawn_matching))
# A cross pair of M is a cell (i', j) with (i, j), (i', j') distinct cells of M.
cross_pairs = {(i2, j) for (i, j) in drawn_matching for (i2, j2) in drawn_matching if (i, j) != (i2, j2)}
check(FIG, "M has twelve cross pairs, and they are the gray cells", len(cross_pairs) == 12 and cross_pairs == drawn_gray,
      len(cross_pairs))
rows = {r for r, _ in drawn_matching}
cols = {c for _, c in drawn_matching}
check(FIG, "the cross pairs are the other cells where a row of M meets a column of M",
      cross_pairs == {(r, c) for r in rows for c in cols} - drawn_matching)

# ---------------------------------------------------------------------------
# The rough count (Section 2.3, 'The count, in rough terms'): with matchings of size M^(x_nu gamma)
# and final lists of length M^(x_k gamma), the table requires x_1 >= 1, x_nu >= 1 + x_1 + ... + x_(nu-1),
# and the final list x_k >= 1 + x_1 + ... + x_(k-1). The least exponents are 1, 2, 4, ..., 2^(k-1).
# ---------------------------------------------------------------------------
RC = "Section 2.3, 'The count, in rough terms'"
ok = True
ok13 = True
for kk in range(1, 41):
    xs = []
    for nu in range(1, kk + 1):
        xs.append(1 + sum(xs))          # x_nu = 1 + x_1 + ... + x_(nu-1)
    ok &= xs == [2 ** (nu - 1) for nu in range(1, kk + 1)]
    # Section 13: a list holds at most M seeds, so x_k gamma <= 1; the largest such gamma is 1/x_k.
    ok13 &= F(1, xs[-1]) == F(2) ** (1 - kk)
check(RC, "the least admissible exponents double (gamma, 2 gamma, 4 gamma, ...), and with k addresses the final lists "
      "need length M^(2^(k-1) gamma)", ok, "k = 1..40")
check("Section 13, 'Concrete parameters'", "final lists of length at least M^(2^(k-1) gamma) and at most M give gamma <= 2^(1-k)",
      ok13, "k = 1..40")

finish()
