"""Pytest suite for symmetrized-shuffling-second-family."""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_ast_zero_float() -> None:
    assert vzf.audit_ast_zero_float() == (0, 0, 0)


def test_oddcols_basic() -> None:
    assert vzf.oddcols(()) == 0
    assert vzf.oddcols((4,)) == 4
    assert vzf.oddcols((3, 1)) == 2
    assert vzf.oddcols((2, 2)) == 0
    assert vzf.oddcols((3, 2)) == 1
    assert vzf.oddcols((4, 3, 1)) == 2
    assert vzf.oddcols((1, 1, 1, 1, 1, 1)) == 0


def test_k_reduction_formula_n8() -> None:
    for lam, row in vzf.RSW_N8.items():
        b = vzf.oddcols(lam)
        a = (8 - b) // 2
        for k, val in enumerate(row):
            assert Fraction(val, 1) == vzf.k_reduction_factor(b, k, a) * row[a]


def test_theorem1_involution_n3_to_n6() -> None:
    for n in (3, 4, 5, 6):
        for j in range(n // 2 + 1):
            in_N, paired = vzf.check_involution_theorem1(n, j)
            assert in_N == (2 ** j) * math.factorial(j) * math.factorial(n - 2 * j)
            assert in_N + paired == math.factorial(n)


def test_two_row_sqrt_matches_overlap_n6_n7_n8() -> None:
    for n, a, want in [(6, 3, 204), (7, 3, 2976), (8, 3, 42240), (8, 4, 11904)]:
        b = n - 2 * a
        ms = vzf.all_matchings(n, a)
        tot = 0
        for m in ms:
            sq = vzf.eval_sqrt_edge(n, m)
            ov = vzf.eval_overlap_expansion(m)
            assert sq == ov
            assert sq >= 1
            tot += sq
        assert math.factorial(a) * math.factorial(b) * tot == want


def test_hook_closed_forms_up_to_n8() -> None:
    assert vzf.odd_hook_gamma(3, 1) == 4
    assert vzf.even_hook_gamma(3, 1) == 1
    assert vzf.odd_hook_gamma(5, 2) == 12
    assert vzf.even_hook_gamma(5, 2) == 2
    assert vzf.odd_hook_gamma(6, 2) == 84
    assert vzf.even_hook_gamma(6, 2) == 12
    assert vzf.odd_hook_gamma(7, 3) == 48
    assert vzf.even_hook_gamma(7, 3) == 6
    assert vzf.odd_hook_gamma(8, 3) == 432
    assert vzf.even_hook_gamma(8, 3) == 48
    assert vzf.odd_hook_gamma(8, 4) == 24


def test_two_row_a2_closed_form() -> None:
    expected = {4: 8, 5: 68, 6: 616, 7: 6048, 8: 64512}
    for n, want in expected.items():
        assert vzf.two_row_a2_gamma(n) == want


def test_pfaffian_cut_identity() -> None:
    for a in range(4):
        m = 2 * a
        for t in range(m + 1):
            mat = [[0] * m for _ in range(m)]
            for i in range(m):
                for j in range(i + 1, m):
                    val = -1 if (i < t and j >= t) else 1
                    mat[i][j] = val
                    mat[j][i] = -val
            assert vzf.pfaffian_exact(mat) == (-1 if t % 2 == 1 else 1)


def test_hp_check_passes() -> None:
    res = hp_check.run_hp_check()
    assert res["dps"] == 50
