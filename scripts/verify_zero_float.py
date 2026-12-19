"""Exact zero-float verifier for the second symmetrized shuffling family.

Strictly forbids floating-point literals, float() calls, and true division (/).
All arithmetic uses Python exact int and fractions.Fraction.
"""
from __future__ import annotations

import ast
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path


def sgn_int(x: int) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def all_partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    out: list[tuple[int, ...]] = []
    for p in range(min(n, max_part), 0, -1):
        for rest in all_partitions(n - p, p):
            out.append((p,) + rest)
    return out


def conj_partition(lam: tuple[int, ...]) -> tuple[int, ...]:
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= j) for j in range(1, lam[0] + 1))


def oddcols(lam: tuple[int, ...]) -> int:
    return sum(1 for x in conj_partition(lam) if x % 2 == 1)


def cycle_type(w: tuple[int, ...]) -> tuple[int, ...]:
    n = len(w)
    vis = [False] * n
    cyc: list[int] = []
    for i in range(n):
        if vis[i]:
            continue
        length = 0
        j = i
        while not vis[j]:
            vis[j] = True
            j = w[j]
            length += 1
        cyc.append(length)
    return tuple(sorted(cyc, reverse=True))


def perm_sign(seq: list[int] | tuple[int, ...]) -> int:
    inv = 0
    m = len(seq)
    for i in range(m):
        si = seq[i]
        for j in range(i + 1, m):
            if si > seq[j]:
                inv += 1
    return -1 if inv % 2 == 1 else 1


def mn_char(lam: tuple[int, ...], mu: tuple[int, ...]) -> int:
    """Exact S_n irreducible character chi^lam(mu) via Murnaghan-Nakayama."""
    memo: dict[tuple[tuple[int, ...], int], int] = {}

    def rec(shape: tuple[int, ...], idx: int) -> int:
        shape = tuple(x for x in shape if x > 0)
        if idx == len(mu):
            return 1 if not shape else 0
        key = (shape, idx)
        if key in memo:
            return memo[key]
        k = mu[idx]
        m = len(shape) + k
        padded = shape + (0,) * k
        beta = [padded[i] + m - 1 - i for i in range(m)]
        bset = set(beta)
        total = 0
        for pos, b in enumerate(beta):
            nb = b - k
            if nb < 0 or nb in bset:
                continue
            ht = sum(1 for x in beta if nb < x < b)
            new_beta = sorted([nb if j == pos else beta[j] for j in range(m)], reverse=True)
            new_shape = tuple(new_beta[i] - (m - 1 - i) for i in range(m))
            total += (-1 if ht % 2 == 1 else 1) * rec(new_shape, idx + 1)
        memo[key] = total
        return total

    return rec(lam, 0)


def all_matchings(n: int, k: int) -> list[tuple[tuple[int, int], ...]]:
    """All unordered k-matchings of {0, ..., n-1} in canonical sorted order."""
    out: list[tuple[tuple[int, int], ...]] = []

    def rec(avail: list[int], left: int, acc: list[tuple[int, int]]) -> None:
        if left == 0:
            out.append(tuple(acc))
            return
        m = len(avail)
        for i in range(m):
            if m - i < 2 * left:
                break
            x = avail[i]
            for j in range(i + 1, m):
                y = avail[j]
                rest = [avail[t] for t in range(i + 1, m) if t != j]
                acc.append((x, y))
                rec(rest, left - 1, acc)
                acc.pop()

    rec(list(range(n)), k, [])
    return out


def crossings(pairs: tuple[tuple[int, int], ...]) -> int:
    a = len(pairs)
    cnt = 0
    for r in range(a):
        i1, j1 = pairs[r]
        for s in range(r + 1, a):
            i2, j2 = pairs[s]
            if (i1 < i2 < j1 < j2) or (i2 < i1 < j2 < j1):
                cnt += 1
    return cnt


def unmatched_points(n: int, pairs: tuple[tuple[int, int], ...]) -> list[int]:
    used = {x for p in pairs for x in p}
    return [x for x in range(n) if x not in used]


def depth_in_matching(u: int, pairs: tuple[tuple[int, int], ...]) -> int:
    return sum(1 for i, j in pairs if i < u < j)


def ninv_2k_by_ctype(n: int, k: int) -> Counter[tuple[int, ...]]:
    """Count sum_{w of cycle type ct} ninv_{(2^k, 1^{n-2k})}(w) exactly."""
    tot: Counter[tuple[int, ...]] = Counter()
    if k == 0:
        for w in itertools.permutations(range(n)):
            tot[cycle_type(w)] += 1
        return tot
    for w in itertools.permutations(range(n)):
        adj = [0] * n
        for i in range(n):
            wi = w[i]
            for j in range(i + 1, n):
                if wi < w[j]:
                    adj[i] |= 1 << j
        memo: dict[tuple[int, int, int], int] = {}

        def mcnt(used: int, left: int, start: int) -> int:
            if left == 0:
                return 1
            if n - start < 2 * left:
                return 0
            key = (used, left, start)
            if key in memo:
                return memo[key]
            res = mcnt(used, left, start + 1)
            if not (used & (1 << start)):
                cand = adj[start] & ~used
                while cand:
                    lsb = cand & -cand
                    cand ^= lsb
                    res += mcnt(used | (1 << start) | lsb, left - 1, start + 1)
            memo[key] = res
            return res

        tot[cycle_type(w)] += mcnt(0, k, 0)
    return tot


def k_reduction_factor(b: int, k: int, a: int) -> Fraction:
    """Exact factor b! / (4^(k-a) * (k-a)! * (b - 2*(k-a))!)."""
    d = k - a
    if d < 0 or 2 * d > b:
        return Fraction(0, 1)
    return Fraction(
        math.factorial(b),
        (4 ** d) * math.factorial(d) * math.factorial(b - 2 * d),
    )


def eval_E_matching(n: int, lam: tuple[int, ...], pairs: tuple[tuple[int, int], ...]) -> int:
    chars = {ct: mn_char(lam, ct) for ct in all_partitions(n)}
    total = 0
    for w in itertools.permutations(range(n)):
        sg = 1
        for i, j in pairs:
            if w[j] < w[i]:
                sg = -sg
        total += sg * chars[cycle_type(w)]
    return total


def eval_sqrt_edge(n: int, pairs: tuple[tuple[int, int], ...]) -> int:
    """Exact integer coefficient [t_1 ... t_a] prod_{e=0}^{n-2} (1 + 2 sum_{r: e in I_r} t_r)^(1/2)."""
    a = len(pairs)
    if a == 0:
        return 1
    cm = [1]
    for m in range(1, a + 1):
        cm.append(cm[-1] * (1 - 2 * (m - 1)))
    poly = [0] * (1 << a)
    poly[0] = 1
    for e in range(n - 1):
        mask = 0
        for r, (i, j) in enumerate(pairs):
            if i <= e and e + 1 <= j:
                mask |= 1 << r
        if mask == 0:
            continue
        new_poly = [0] * (1 << a)
        sub = mask
        while True:
            wt = cm[sub.bit_count()]
            comp = ((1 << a) - 1) ^ sub
            s = comp
            while True:
                if poly[s]:
                    new_poly[s | sub] += poly[s] * wt
                if s == 0:
                    break
                s = (s - 1) & comp
            if sub == 0:
                break
            sub = (sub - 1) & mask
        poly = new_poly
    return poly[(1 << a) - 1]


def set_partitions_of(items: tuple[int, ...]) -> list[tuple[tuple[int, ...], ...]]:
    if not items:
        return [()]
    first = items[0]
    rest = items[1:]
    out: list[tuple[tuple[int, ...], ...]] = []
    for sp in set_partitions_of(rest):
        for idx in range(len(sp)):
            out.append(sp[:idx] + ((first,) + sp[idx],) + sp[idx + 1:])
        out.append(((first,),) + sp)
    return out


def eval_overlap_expansion(pairs: tuple[tuple[int, int], ...]) -> int:
    """Exact sum_{tau |- [a]} prod_{B in tau} (-2)^{|B|-1} (|B|-1)! |bigcap_{r in B} I_r|."""
    a = len(pairs)
    if a == 0:
        return 1
    total = 0
    for sp in set_partitions_of(tuple(range(a))):
        prod = 1
        for blk in sp:
            m = len(blk)
            ov = max(0, min(pairs[r][1] for r in blk) - max(pairs[r][0] for r in blk))
            if ov == 0:
                prod = 0
                break
            wt = ((-2) ** (m - 1)) * math.factorial(m - 1)
            prod *= wt * ov
        total += prod
    return total


def odd_hook_gamma(n: int, a: int) -> int:
    b = n - 2 * a
    return math.factorial(a) * math.factorial(b) * math.comb(n + 1, 2 * a + 1)


def even_hook_gamma(n: int, a: int) -> int:
    b = n - 2 * a
    return math.factorial(a) * math.factorial(b - 1) * math.comb(n, 2 * a + 1)


def two_row_a2_gamma(n: int) -> int:
    b = n - 4
    return 2 * math.factorial(b) * (10 * math.comb(n + 1, 6) + 4 * math.comb(n + 1, 5))


def pfaffian_exact(mat: list[list[int]]) -> int:
    """Exact recursive Pfaffian of an even skew-symmetric integer matrix."""
    m = len(mat)
    if m == 0:
        return 1
    if m % 2 == 1:
        return 0
    if m == 2:
        return mat[0][1]
    total = 0
    for j in range(1, m):
        if mat[0][j] == 0:
            continue
        idxs = [i for i in range(1, m) if i != j]
        sub = [[mat[r][c] for c in idxs] for r in idxs]
        sg = -1 if (j - 1) % 2 == 1 else 1
        total += sg * mat[0][j] * pfaffian_exact(sub)
    return total


def check_involution_theorem1(n: int, j: int) -> tuple[int, int]:
    """Verify the sign-reversing involution w -> s_r w s_r on S_n \\ N_{sigma_0}."""
    pairs_0 = [(2 * r, 2 * r + 1) for r in range(j)]
    pair_sets = {frozenset(p) for p in pairs_0}
    in_N = 0
    paired = 0
    for w in itertools.permutations(range(n)):
        indeg = [0] * j
        for p in range(j):
            img = frozenset((w[2 * p], w[2 * p + 1]))
            if img in pair_sets:
                q = min(img) // 2
                indeg[q] += 1
        zeros = [q for q in range(j) if indeg[q] == 0]
        if not zeros:
            in_N += 1
            continue
        r = zeros[0]

        def sr(x: int) -> int:
            if x == 2 * r:
                return 2 * r + 1
            if x == 2 * r + 1:
                return 2 * r
            return x

        wp = tuple(sr(w[sr(i)]) for i in range(n))
        assert wp != w
        indeg2 = [0] * j
        for p in range(j):
            img = frozenset((wp[2 * p], wp[2 * p + 1]))
            if img in pair_sets:
                q = min(img) // 2
                indeg2[q] += 1
        r2 = [q for q in range(j) if indeg2[q] == 0][0]
        assert r2 == r
        wpp = tuple(sr(wp[sr(i)]) for i in range(n))
        assert wpp == w
        assert cycle_type(wp) == cycle_type(w)
        s1 = 1
        s2 = 1
        for p in range(j):
            if w[2 * p + 1] < w[2 * p]:
                s1 = -s1
            if wp[2 * p + 1] < wp[2 * p]:
                s2 = -s2
        assert s2 == -s1
        paired += 1
    expected_N = (2 ** j) * math.factorial(j) * math.factorial(n - 2 * j)
    assert in_N == expected_N
    return in_N, paired


def audit_ast_zero_float() -> tuple[int, int, int]:
    """Audit this script's own AST for float literals, float() calls, and true division (/)."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, true_divs)


# Published RSW (Mem. AMS 228 (2014), Sec. 5.2) reference table for n = 8
RSW_N8: dict[tuple[int, ...], tuple[int, ...]] = {
    (8,): (40320, 564480, 2116800, 2116800, 264600),
    (7, 1): (0, 60480, 453600, 680400, 113400),
    (6, 1, 1): (0, 6720, 50400, 75600, 12600),
    (6, 2): (0, 0, 64512, 193536, 48384),
    (5, 2, 1): (0, 0, 8064, 24192, 6048),
    (5, 1, 1, 1): (0, 0, 6048, 18144, 4536),
    (4, 2, 2): (0, 0, 1344, 4032, 1008),
    (4, 1, 1, 1, 1): (0, 0, 672, 2016, 504),
    (5, 3): (0, 0, 0, 42240, 21120),
    (4, 3, 1): (0, 0, 0, 5376, 2688),
    (4, 2, 1, 1): (0, 0, 0, 4544, 2272),
    (3, 3, 2): (0, 0, 0, 960, 480),
    (3, 2, 2, 1): (0, 0, 0, 896, 448),
    (3, 2, 1, 1, 1): (0, 0, 0, 512, 256),
    (3, 1, 1, 1, 1, 1): (0, 0, 0, 432, 216),
    (2, 2, 2, 1, 1): (0, 0, 0, 128, 64),
    (2, 1, 1, 1, 1, 1, 1): (0, 0, 0, 48, 24),
    (4, 4): (0, 0, 0, 0, 11904),
    (3, 3, 1, 1): (0, 0, 0, 0, 1584),
    (2, 2, 2, 2): (0, 0, 0, 0, 384),
    (2, 2, 1, 1, 1, 1): (0, 0, 0, 0, 192),
    (1, 1, 1, 1, 1, 1, 1, 1): (0, 0, 0, 0, 24),
}


def run_all() -> dict[str, object]:
    ast_tuple = audit_ast_zero_float()
    assert ast_tuple == (0, 0, 0), f"AST audit failed: {ast_tuple}"

    # 1. Theorem 1: adjacent-matching trace identity + involution (n <= 6)
    thm1_cases = 0
    for n in range(0, 7):
        parts = all_partitions(n)
        for j in range(0, n // 2 + 1):
            in_N, paired = check_involution_theorem1(n, j)
            assert in_N + paired == math.factorial(n)
            cts: Counter[tuple[int, ...]] = Counter()
            for w in itertools.permutations(range(n)):
                sg = 1
                for r in range(j):
                    if w[2 * r + 1] < w[2 * r]:
                        sg = -sg
                cts[cycle_type(w)] += sg
            want_nz = (2 ** j) * math.factorial(j) * math.factorial(n - 2 * j)
            for lam in parts:
                val = sum(c * mn_char(lam, ct) for ct, c in cts.items())
                want = want_nz if oddcols(lam) == n - 2 * j else 0
                assert val == want, f"Thm 1 fail: n={n} j={j} lam={lam}: {val} != {want}"
                thm1_cases += 1

    # 2. Theorem 2: universal k-reduction + exact eigenvalues for ALL n <= 6
    gammas: dict[tuple[int, int, tuple[int, ...]], int] = {}
    thm2_cases = 0
    for n in range(0, 7):
        parts = all_partitions(n)
        for k in range(0, n // 2 + 1):
            cts = ninv_2k_by_ctype(n, k)
            for lam in parts:
                gammas[(n, k, lam)] = sum(c * mn_char(lam, ct) for ct, c in cts.items())
        for lam in parts:
            b = oddcols(lam)
            a = (n - b) // 2
            base = gammas[(n, a, lam)]
            assert base > 0
            for k in range(0, n // 2 + 1):
                got = Fraction(gammas[(n, k, lam)], 1)
                want = k_reduction_factor(b, k, a) * base
                assert got == want, f"Thm 2 fail: n={n} k={k} lam={lam}: {got} != {want}"
                thm2_cases += 1

    # Also cross-check RSW published n = 8 table against Theorems 2, 3, and 4
    rsw_n8_checks = 0
    for lam, row in RSW_N8.items():
        b = oddcols(lam)
        a = (8 - b) // 2
        base = row[a]
        for k, val in enumerate(row):
            want = k_reduction_factor(b, k, a) * base
            assert Fraction(val, 1) == want, f"RSW n=8 k-red fail: {lam} k={k}"
            rsw_n8_checks += 1
    assert RSW_N8[(8,)][0] == math.factorial(8)
    assert RSW_N8[(7, 1)][1] == odd_hook_gamma(8, 1)
    assert RSW_N8[(6, 1, 1)][1] == even_hook_gamma(8, 1)
    assert RSW_N8[(5, 1, 1, 1)][2] == odd_hook_gamma(8, 2)
    assert RSW_N8[(4, 1, 1, 1, 1)][2] == even_hook_gamma(8, 2)
    assert RSW_N8[(3, 1, 1, 1, 1, 1)][3] == odd_hook_gamma(8, 3)
    assert RSW_N8[(2, 1, 1, 1, 1, 1, 1)][3] == even_hook_gamma(8, 3)
    assert RSW_N8[(1,) * 8][4] == odd_hook_gamma(8, 4)
    assert RSW_N8[(6, 2)][2] == two_row_a2_gamma(8)

    # 3. Theorem 3: exact matching-level sqrt-GF & overlap expansion for two-row (n-a, a)
    thm3_matchings = 0
    thm3_min_val = 10 ** 9
    for n in range(0, 7):
        for a in range(0, n // 2 + 1):
            lam = () if n == 0 else ((n - a, a) if a > 0 else (n,))
            b = n - 2 * a
            norm = (2 ** a) * math.factorial(a) * math.factorial(b)
            ms = all_matchings(n, a)
            tot_sqrt = 0
            for m in ms:
                ev = eval_E_matching(n, lam, m)
                sq = eval_sqrt_edge(n, m)
                ov = eval_overlap_expansion(m)
                assert sq == ov, f"Overlap != sqrt: n={n} a={a} m={m}"
                assert ev == norm * sq, f"Thm 3 fail: n={n} a={a} m={m}: {ev} != {norm*sq}"
                assert sq >= 1
                if sq < thm3_min_val:
                    thm3_min_val = sq
                tot_sqrt += sq
                thm3_matchings += 1
            assert math.factorial(a) * math.factorial(b) * tot_sqrt == gammas[(n, a, lam)]

    # Check sqrt == overlap on ALL matchings of (n,a) in {(7,3),(8,3),(8,4)}
    sqrt_eq_ov_extra = 0
    for n, a, rsw_val in [(7, 3, 2976), (8, 3, 42240), (8, 4, 11904)]:
        b = n - 2 * a
        ms = all_matchings(n, a)
        tot = 0
        for m in ms:
            sq = eval_sqrt_edge(n, m)
            ov = eval_overlap_expansion(m)
            assert sq == ov
            assert sq >= 1
            tot += sq
            sqrt_eq_ov_extra += 1
        assert math.factorial(a) * math.factorial(b) * tot == rsw_val

    # Check explicit a = 2 closed form for n = 4..10 against sqrt_edge sum
    a2_checks = 0
    for n in range(4, 11):
        b = n - 4
        ms = all_matchings(n, 2)
        tot = sum(eval_sqrt_edge(n, m) for m in ms)
        assert 2 * math.factorial(b) * tot == two_row_a2_gamma(n)
        assert Fraction(5 * n - 8, 3) * math.comb(n + 1, 5) == Fraction(tot, 1)
        a2_checks += 1

    # 4. Theorem 4: exact matching-level depth formulas for ALL hooks (n <= 6) + Pfaffian
    thm4_matchings = 0
    for n in range(2, 7):
        for a in range(1, n // 2 + 1):
            b = n - 2 * a
            lam_odd = (b + 1,) + (1,) * (2 * a - 1)
            ms = all_matchings(n, a)
            tot_odd = 0
            for m in ms:
                ev = eval_E_matching(n, lam_odd, m)
                unm = unmatched_points(n, m)
                od = sum(1 for u in unm if depth_in_matching(u, m) % 2 == 1)
                sg_cr = -1 if crossings(m) % 2 == 1 else 1
                want = (2 ** a) * math.factorial(a - 1) * math.factorial(b) * sg_cr * (a + od)
                assert ev == want, f"Odd hook fail: n={n} a={a} m={m}: {ev} != {want}"
                tot_odd += sg_cr * (a + od)
                thm4_matchings += 1
            assert math.factorial(a - 1) * math.factorial(b) * tot_odd == odd_hook_gamma(n, a)
            assert gammas[(n, a, lam_odd)] == odd_hook_gamma(n, a)

            if b >= 1:
                lam_even = (b,) + (1,) * (2 * a)
                tot_even = 0
                for m in ms:
                    ev = eval_E_matching(n, lam_even, m)
                    unm = unmatched_points(n, m)
                    sd = sum((-1) ** depth_in_matching(u, m) for u in unm)
                    sg_cr = -1 if crossings(m) % 2 == 1 else 1
                    want = (2 ** a) * math.factorial(a) * math.factorial(b - 1) * sg_cr * sd
                    assert ev == want, f"Even hook fail: n={n} a={a} m={m}: {ev} != {want}"
                    tot_even += sg_cr * sd
                    thm4_matchings += 1
                assert math.factorial(a) * math.factorial(b - 1) * tot_even == even_hook_gamma(n, a)
                assert gammas[(n, a, lam_even)] == even_hook_gamma(n, a)

    # Check Pfaffian identity Pf(J_T^(u)) == (-1)^t for all 2a <= 6 and all cuts t in [0, 2a]
    pf_checks = 0
    for a in range(0, 4):
        m = 2 * a
        for t in range(0, m + 1):
            mat = [[0] * m for _ in range(m)]
            for i in range(m):
                for j in range(i + 1, m):
                    val = -1 if (i < t and j >= t) else 1
                    mat[i][j] = val
                    mat[j][i] = -val
            want = -1 if t % 2 == 1 else 1
            got = pfaffian_exact(mat)
            assert got == want, f"Pf fail: a={a} t={t}: {got} != {want}"
            pf_checks += 1

    # Check exact hook binomial sums for all n <= 10, a >= 1
    hook_sum_checks = 0
    for n in range(2, 11):
        for a in range(1, n // 2 + 1):
            lhs_o = a * math.comb(n, 2 * a) + sum(
                math.comb(u - 1, t) * math.comb(n - u, 2 * a - t)
                for u in range(1, n + 1)
                for t in range(1, 2 * a, 2)
            )
            assert lhs_o == a * math.comb(n + 1, 2 * a + 1)
            hook_sum_checks += 1
            if n - 2 * a >= 1:
                lhs_e = sum(
                    ((-1) ** t) * math.comb(u - 1, t) * math.comb(n - u, 2 * a - t)
                    for u in range(1, n + 1)
                    for t in range(0, 2 * a + 1)
                )
                assert lhs_e == math.comb(n, 2 * a + 1)
                hook_sum_checks += 1

    summary = {
        "ast_audit": list(ast_tuple),
        "thm1_cases_n_le_6": thm1_cases,
        "thm2_cases_n_le_6": thm2_cases,
        "rsw_n8_kred_checks": rsw_n8_checks,
        "thm3_direct_matchings_n_le_6": thm3_matchings,
        "thm3_min_val_n_le_6": thm3_min_val,
        "thm3_extra_sqrt_eq_ov_n7_n8": sqrt_eq_ov_extra,
        "thm3_a2_closed_form_n4_to_10": a2_checks,
        "thm4_direct_hook_matchings_n_le_6": thm4_matchings,
        "pfaffian_checks_2a_le_6": pf_checks,
        "hook_binomial_checks_n_le_10": hook_sum_checks,
    }
    print(json.dumps(summary, indent=2))
    return summary


if __name__ == "__main__":
    run_all()
