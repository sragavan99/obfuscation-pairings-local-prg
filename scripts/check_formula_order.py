"""Checks the depth bound D_* = 384 + 128 ceil(log Z_len) of Lemma 5.15, the order bound
l <= 2^514 Z_len^128 and the exponents of Lemma 9.6 (E_l = 2^9 j_p and t_0 = O_H(Y^(4E_l + 16j_p + 17))).

For Lemma 5.15 the script builds AND/NOT circuits of fan-in two for the pieces named in the proof
(selections by a literal, a table on six inputs, the three-to-two adder step, and the final adder of
two words), checks their truth tables, and measures their depth (NOT gates counted). For Lemma 9.6 it
redoes the bookkeeping of exponents of Y, as linear forms in j_p and E_l, from the definitions the
proof cites.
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
import math
import random
from fractions import Fraction as F

L515 = "Lemma 5.15, proof"
L96 = "Lemma 9.6"

# ---------------------------------------------------------------------------
# AND/NOT circuits of fan-in two. A node is ('v', name), ('c', bit), ('n', x) or ('a', x, y).
# ---------------------------------------------------------------------------
_depth = {}


def depth(x):
    key = id(x)
    if key in _depth:
        return _depth[key][1]
    if x[0] in ("v", "c"):
        d = 0
    elif x[0] == "n":
        d = depth(x[1]) + 1
    else:
        d = max(depth(x[1]), depth(x[2])) + 1
    _depth[key] = (x, d)
    return d


def ev(x, env, memo=None):
    if memo is None:
        memo = {}
    key = id(x)
    if key in memo:
        return memo[key]
    t = x[0]
    if t == "v":
        r = env[x[1]]
    elif t == "c":
        r = x[1]
    elif t == "n":
        r = 1 - ev(x[1], env, memo)
    else:
        r = ev(x[1], env, memo) & ev(x[2], env, memo)
    memo[key] = r
    return r


def V(name):
    return ("v", name)


def NOT(x):
    return ("n", x)


def AND(x, y):
    return ("a", x, y)


def OR(x, y):
    return NOT(AND(NOT(x), NOT(y)))


def XOR(x, y):
    return AND(NOT(AND(x, y)), NOT(AND(NOT(x), NOT(y))))


def AND_TREE(xs):
    xs = list(xs)
    if not xs:
        return ("c", 1)
    while len(xs) > 1:
        xs = [AND(xs[i], xs[i + 1]) if i + 1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]


def OR_TREE(xs):
    xs = list(xs)
    if not xs:
        return ("c", 0)
    return NOT(AND_TREE([NOT(x) for x in xs]))


def MUX(s, x0, x1):
    """x1 if s = 1, else x0."""
    return OR(AND(NOT(s), x0), AND(s, x1))


def literal(c, x):
    """The literal c xor x for a constant bit c."""
    return NOT(x) if c else x


# --- Selections -------------------------------------------------------------------------------
# A gate with q <= 6 inputs: b_j = (constant colour) xor psi_j is a literal; b_out = tab(b_1..b_6) is a
# disjunction of at most 64 conjunctions of six literals; a bit of the label of b_out is a selection of
# the two label vectors by b_out, and the colour is b_out xor psi_w. A word of v_{w_j, b_j} is a
# selection between two words by the literal b_j; a partial product is one AND with a bit of B.
random.seed(5)
worst = 0
ok = True
for trial in range(20):
    colours = [random.randrange(2) for _ in range(6)]
    table = [random.randrange(2) for _ in range(64)]
    lits = [literal(colours[j], V(f"psi{j}")) for j in range(6)]
    terms = []
    for idx in range(64):
        if table[idx]:
            bits = [(idx >> j) & 1 for j in range(6)]
            terms.append(AND_TREE([lits[j] if bits[j] else NOT(lits[j]) for j in range(6)]))
    b_out = OR_TREE(terms)
    label_bit = MUX(b_out, V("v0"), V("v1"))
    colour = XOR(b_out, V("psiw"))
    word_bit = MUX(lits[0], V("u0"), V("u1"))
    partial = AND(word_bit, V("B"))
    source = MUX(V("x"), V("v0"), V("v1"))                 # active label of an input wire
    source_colour = XOR(V("x"), V("psiw"))
    names = [f"psi{j}" for j in range(6)] + ["v0", "v1", "psiw", "u0", "u1", "B", "x"]
    for vals in itertools.product((0, 1), repeat=9):
        env = dict(zip(names, vals + (0, 0, 0, 0)))
        bs = [colours[j] ^ env[f"psi{j}"] for j in range(6)]
        out = table[sum(bs[j] << j for j in range(6))]
        memo = {}
        ok &= ev(b_out, env, memo) == out
        ok &= ev(label_bit, env, memo) == (env["v1"] if out else env["v0"])
        ok &= ev(colour, env, memo) == out ^ env["psiw"]
    for p0, u0, u1, bb in itertools.product((0, 1), repeat=4):
        env = {"psi0": p0, "u0": u0, "u1": u1, "B": bb}
        ok &= ev(partial, env) == (u1 if colours[0] ^ p0 else u0) & bb
    for x, v0, v1, pw in itertools.product((0, 1), repeat=4):
        env = {"x": x, "v0": v0, "v1": v1, "psiw": pw}
        ok &= ev(source, env) == (v1 if x else v0) and ev(source_colour, env) == x ^ pw
    worst = max(worst, depth(b_out), depth(label_bit), depth(colour), depth(partial), depth(source), depth(source_colour))
check(L515, "a table on at most six inputs is a disjunction of at most 64 = 2^6 conjunctions of six literals", 2 ** 6 == 64)
check(L515, "the selections (literals, words, b_out, the label bit and colour, partial products, source labels) "
      "have AND/NOT depth below 256", ok and worst < 256, f"circuits correct on all inputs; largest depth {worst}")

# --- Three-to-two adder step: bitwise sum and shifted majority, depth at most 16 ---------------
a, b, c = V("a"), V("b"), V("c")
xor3 = XOR(XOR(a, b), c)
maj = NOT(AND(AND(NOT(AND(a, b)), NOT(AND(a, c))), NOT(AND(b, c))))
ok = True
for va, vb, vc in itertools.product((0, 1), repeat=3):
    env = {"a": va, "b": vb, "c": vc}
    s, m = ev(xor3, env), ev(maj, env)
    ok &= va + vb + vc == s + 2 * m
check(L515, "replacing three words by their bitwise sum and their shifted majority keeps the sum, in AND/NOT depth at most 16",
      ok and max(depth(xor3), depth(maj)) <= 16, f"depths {depth(xor3)} and {depth(maj)}")

# --- Rounds: n'' - floor(n''/3) - 2 <= (2/3)(n'' - 2), and 4(1 + ceil(log Z)) rounds leave two words ----
ok = all(3 * (n - n // 3 - 2) <= 2 * (n - 2) for n in range(3, 200001))
check(L515, "a round on n'' >= 3 words leaves n'' - floor(n''/3) words, and n'' - floor(n''/3) - 2 <= (2/3)(n'' - 2)",
      ok, "n'' = 3..200000")


def rounds(n):
    r = 0
    while n > 2:
        n -= n // 3
        r += 1
    return r


def ceil_log(z):
    return (z - 1).bit_length()


ok = True
worst_ratio = F(0)
for z in list(range(1, 5001)) + [2 ** j + d for j in range(13, 400, 7) for d in (-1, 0, 1)]:
    # the number of rounds is nondecreasing in the number of words, so n_s = Z is the worst case
    need = rounds(z)
    ok &= need <= 4 * (1 + ceil_log(z))
    worst_ratio = max(worst_ratio, F(need, 4 * (1 + ceil_log(z))))
ok &= all(rounds(n) <= rounds(n + 1) for n in range(1, 5000))
check(L515, "4(1 + ceil(log Z_len)) rounds take n_s <= Z_len words down to two", ok,
      f"Z_len = 1..5000 and near powers of two up to 2^400; rounds used / allowed <= {float(worst_ratio):.3f}")
check(L515, "4(1 + ceil(log Z_len)) rounds of depth 16 have depth 64(1 + ceil(log Z_len))", 4 * 16 == 64)


# --- Last addition: bit i is p_i XOR c_i, with c_i = OR over j < i of (g_j AND p_{j+1} AND ... AND p_{i-1}) ---
def adder(L):
    A = [V(f"a{i}") for i in range(L)]
    Bw = [V(f"b{i}") for i in range(L)]
    g = [AND(A[i], Bw[i]) for i in range(L)]
    p = [XOR(A[i], Bw[i]) for i in range(L)]
    out = []
    for i in range(L):
        c_in = OR_TREE([AND_TREE([g[j]] + p[j + 1:i]) for j in range(i)])
        out.append(XOR(p[i], c_in))
    return out


ok_correct = True
ok_depth = True
largest = []
for L in list(range(1, 25)) + [32, 48]:
    out = adder(L)
    d = max(depth(o) for o in out)
    ok_depth &= d < 64 * (1 + ceil_log(L))
    if L in (1, 8, 24, 48):
        largest.append(f"L={L}: {d}")
    if L <= 6:
        cases = itertools.product(range(2 ** L), repeat=2)
    else:
        rnd = random.Random(L)
        cases = [(rnd.randrange(2 ** L), rnd.randrange(2 ** L)) for _ in range(10)]
    for x, y in cases:
        env = {f"a{i}": (x >> i) & 1 for i in range(L)}
        env.update({f"b{i}": (y >> i) & 1 for i in range(L)})
        memo = {}
        val = sum(ev(out[i], env, memo) << i for i in range(L))
        ok_correct &= val == (x + y) % (2 ** L)
check(L515, "the last addition of two L_y-bit words, with balanced trees, has depth below 64(1 + ceil(log Z_len)) as L_y <= Z_len",
      ok_correct and ok_depth, "adder correct (all inputs for L <= 6, random inputs for L = 7..24, 32, 48); depths " + ", ".join(largest))

# --- The total and the size --------------------------------------------------------------------
ok = all(256 + 128 * (1 + c_) == 384 + 128 * c_ for c_ in range(0, 1000))
check(L515, "256 + 128(1 + ceil(log Z_len)) = D_* = 384 + 128 ceil(log Z_len)", ok)
check("Lemma 5.15", "unfolding a fan-in-two circuit of depth D_* gives a formula of size at most 2^(D_*+1) = s_0",
      all(sum(2 ** i for i in range(D + 1)) <= 2 ** (D + 1) for D in range(0, 600)), "a binary tree of depth D has 2^(D+1) - 1 nodes")
# n_s = 12 l_p + h + 1 summands (a label bit, 12 products of l_p partial products each, h words omega_v)
# and n_s <= Z_len = 2^16 (1 + L_y + h + l_p).
check(L515, "y is a sum of at most n_s = 12 l_p + h + 1 words, and n_s <= Z_len = 2^16(1 + L_y + h + l_p)",
      2 * 6 == 12 and all(12 * lp + h + 1 <= 2 ** 16 * (1 + Ly + h + lp)
                          for lp in (1, 10, 1000) for h in (1, 32, 10 ** 6) for Ly in (1, 100)),
      "6 products of two 2-vectors = 12 scalar products")

# ---------------------------------------------------------------------------
# Lemma 9.6: the order bound and the exponents.
# ---------------------------------------------------------------------------
ok = True
for Z in list(range(2 ** 16, 2 ** 16 + 3000)) + [2 ** j + d for j in range(17, 300, 11) for d in (-1, 0, 1)]:
    Dstar = 384 + 128 * ceil_log(Z)
    # D_* <= 512 + 128 log Z  <=>  2^(D_* - 512) <= Z^128 ; and l = 2 s_0 = 2^(D_* + 2) <= 2^514 Z^128
    ok &= 2 ** (Dstar - 384) <= 2 ** 128 * Z ** 128
    ok &= 2 ** (Dstar + 2) <= 2 ** 514 * Z ** 128
check(L96 + ", proof", "D_* = 384 + 128 ceil(log Z_len) <= 512 + 128 log Z_len, and l = 2^(D_*+2) <= 4 * 2^512 Z_len^128 = 2^514 Z_len^128",
      ok and 4 * 2 ** 512 == 2 ** 514, "Z_len = 2^16..2^16+2999 and near powers of two up to 2^300")
check(L96, "Z_len = O_H(Y^(4 j_p)) gives Z_len^128 = O_H(Y^(2^9 j_p)), so E_l = 2^9 j_p", 128 * 4 == 2 ** 9)


# Exponents of Y as linear forms a*j_p + b*E_l + c, stored as (a, b, c). A maximum of two forms is
# taken only when one dominates the other for every j_p >= 6 with E_l = 2^9 j_p.
def lf(a=0, b=0, c=0):
    return (F(a), F(b), F(c))


def plus(*fs):
    return tuple(sum(f[i] for f in fs) for i in range(3))


def at(f, jp):
    return f[0] * jp + f[1] * 512 * jp + f[2]


def dominates(f, g):
    """f >= g for every j_p >= 6 (both are affine in j_p once E_l = 2^9 j_p)."""
    slope = (f[0] + 512 * f[1]) - (g[0] + 512 * g[1])
    return at(f, 6) >= at(g, 6) and slope >= 0


def mx(f, g):
    if dominates(f, g):
        return f
    assert dominates(g, f), "no dominant term"
    return g


one = lf(c=1)
W = one                           # W = Y + ceil(log(2M+2)) with log M <= H log Y: O_H(Y)
ntrk = one                        # n_trk = 1 + 8 log M (Definition 3.17: 1 + 4 b_M, b_M = 2 log M)
logM = one
kappa = lf(a=4)                   # kappa = kappa_0 W^(4 j_p)
Pp = mx(kappa, lf(c=0))           # P_p = C_p kappa + 1
lp = mx(kappa, lf(c=4))           # l_p = C_p kappa + 2W^4
lm = lp                           # l_m = 2 l_p + 1
wB = lm                           # w_B = 192 l_m
Lomega = mx(lp, lf(c=4))          # L_omega = 2 l_p + 2W^4 + 8
h = lf(c=5)                       # h_s = Y^5
Ly = Lomega                       # L_y = L_omega + ceil(log(h_s + 1))
Zlen = mx(mx(Ly, h), lp)          # Z_len = 2^16 (1 + L_y + h_s + l_p)
Nfe = one                         # N_fe <= Y
NB = plus(wB, lp)                 # N_B = 2 w_B l_p
Am = plus(ntrk, lm)               # A_m = n_trk (65 l_m + 1)
nf = plus(Am, Ly)                 # n_f = A_m L_y
Jloc = mx(plus(logM, ntrk, lp), plus(Am, Lomega))   # (1 + 2 log M) n_trk (4 l_p + 1) + A_m L_omega
l = lf(b=1)                       # l <= 2^514 Z_len^128 = O_H(Y^(E_l))
Jl = plus(l, l)                   # J_l = (l-1) l < l^2
Jp = plus(Jl, Jloc)               # J' = J_l (1 + J_loc)
dh = plus(h, h)                   # d_h = h^3 - (h-1)^3 <= 3 h^2
te = plus(nf, Jl, Jp, plus(h, h, h))            # t_e <= n_f J_l J' (h^3 + h d_h) <= n_f J_l J' * 4h^3
tomega = plus(Am, Lomega, h)                    # t_omega = A_m L_omega h
P0 = mx(mx(plus(ntrk, lp), plus(Am, Lomega)), plus(nf, mx(plus(l, l), plus(Jl, Jp, dh))))
t0 = mx(te, tomega)

ok = Zlen == lf(a=4) and lp == lf(a=4) and kappa == lf(a=4) and wB == lf(a=4) and Ly == lf(a=4)
check(L96, "kappa, P_p, l_p, l_m, w_B, the smudging length, the length of y and Z_len are O_H(Y^(4 j_p)) (j_p >= 6)",
      ok and dominates(lf(a=4), h))
check(L96 + ", proof", "h_s = Y^5 <= Y^(4 j_p) since j_p >= 6", 5 <= 4 * 6)
check(L96, "N_fe + N_B = O_H(Y^(8 j_p))", mx(Nfe, NB) == lf(a=8))
check(L96, "A_m = O_H(Y^(4 j_p + 1))", Am == lf(a=4, c=1))
check(L96, "n_f and J_loc are O_H(Y^(8 j_p + 1))", nf == lf(a=8, c=1) and Jloc == lf(a=8, c=1))
check(L96, "t_0 = O_H(Y^(4E_l + 16 j_p + 17))", t0 == lf(a=16, b=4, c=17), f"{t0[1]} E_l + {t0[0]} j_p + {t0[2]}")
check(L96 + ", proof", "the exponent of t_e is (8j_p + 1) + 4E_l + (8j_p + 1) + 15 = 4E_l + 16j_p + 17",
      plus(lf(a=8, c=1), lf(b=4), lf(a=8, c=1), lf(c=15)) == lf(a=16, b=4, c=17))
check(L96, "P_0 and t_omega are within O_H(Y^(4E_l + 16 j_p + 17))", dominates(t0, P0) and dominates(t0, tomega),
      f"P_0: {P0[1]} E_l + {P0[0]} j_p + {P0[2]}; t_omega: {tomega[0]} j_p + {tomega[2]}")
check(L96 + ", proof", "d_h = h^3 - (h-1)^3 <= 3h^2", all(hh ** 3 - (hh - 1) ** 3 <= 3 * hh * hh for hh in range(1, 10 ** 4)))
# Restated definitions used in the proof.
check(L96 + ", proof", "n_trk = 1 + 8 log M (Definition 3.17: n_trk = 1 + 4 b_M with b_M = 2 log M)",
      all(1 + 4 * (2 * lg) == 1 + 8 * lg for lg in range(0, 100)))
check(L96 + ", proof", "w_B = 192 l_m (Definition 5.10: w_B = 6 * 32 * l_m)", 6 * 32 == 192)

finish()
