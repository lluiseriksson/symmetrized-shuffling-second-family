"""High-precision (50-dps mpmath) numerical cross-check.

NOTE: mpmath provides independent high-precision numerical cross-checking only;
exactness is established analytically in the paper and by exact integer/Fraction
checks in scripts/verify_zero_float.py.
"""
from __future__ import annotations

import json
import math
import mpmath as mp

mp.mp.dps = 50


def run_hp_check() -> dict[str, object]:
    max_err = mp.mpf("0")

    def check_eq(lhs: mp.mpf, rhs: mp.mpf) -> None:
        nonlocal max_err
        scale = max(mp.mpf("1"), abs(rhs))
        err = abs(lhs - rhs) / scale
        if err > max_err:
            max_err = err
        assert err < mp.mpf("1e-45"), f"mpmath mismatch: {lhs} vs {rhs} (rel_err={err})"

    # Cross-check k-reduction ratio against published RSW n=8 row for (8)
    base8 = mp.mpf(40320)
    for k, val in enumerate([40320, 564480, 2116800, 2116800, 264600]):
        fac = mp.factorial(8) / (mp.power(4, k) * mp.factorial(k) * mp.factorial(8 - 2 * k))
        check_eq(fac * base8, mp.mpf(val))

    # Cross-check odd and even hooks for n=2..30 via loggamma ratios
    for n in range(2, 31):
        for a in range(1, min(n // 2, 6) + 1):
            b = n - 2 * a
            lhs_o = mp.exp(
                mp.loggamma(a + 1)
                + mp.loggamma(b + 1)
                + mp.loggamma(n + 2)
                - mp.loggamma(2 * a + 2)
                - mp.loggamma(n - 2 * a + 1)
            )
            rhs_o = mp.mpf(math.factorial(a) * math.factorial(b) * math.comb(n + 1, 2 * a + 1))
            check_eq(lhs_o, rhs_o)
            if b >= 1:
                lhs_e = mp.exp(
                    mp.loggamma(a + 1)
                    + mp.loggamma(b)
                    + mp.loggamma(n + 1)
                    - mp.loggamma(2 * a + 2)
                    - mp.loggamma(n - 2 * a)
                )
                rhs_e = mp.mpf(math.factorial(a) * math.factorial(b - 1) * math.comb(n, 2 * a + 1))
                check_eq(lhs_e, rhs_e)

    # Cross-check a=2 two-row closed form for n=4..30
    for n in range(4, 31):
        b = n - 4
        lhs = mp.mpf(2) * mp.factorial(b) * (mp.mpf(5 * n - 8) / mp.mpf(3)) * mp.binomial(n + 1, 5)
        rhs = mp.mpf(2 * math.factorial(b) * (10 * math.comb(n + 1, 6) + 4 * math.comb(n + 1, 5)))
        check_eq(lhs, rhs)

    # Cross-check (1 + 2x)^(1/2) expansion coefficients up to m = 12
    for m in range(1, 13):
        coeff_exact = mp.mpf(1)
        for j in range(m):
            coeff_exact *= mp.mpf(1) - mp.mpf(2 * j)
        coeff_binom = mp.binomial(mp.mpf("0.5"), m) * mp.power(2, m) * mp.factorial(m)
        check_eq(coeff_binom, coeff_exact)

    # Cross-check k-reduction ratio against published n=6 and n=7 values
    for b, k, a, base, val in [
        (6, 2, 0, 720, 8100),
        (6, 3, 0, 720, 1350),
        (4, 2, 1, 840, 2520),
        (4, 3, 1, 840, 630),
        (2, 3, 2, 616, 308),
        (5, 2, 1, 6720, 33600),
        (5, 3, 1, 6720, 25200),
        (3, 3, 2, 6048, 9072),
    ]:
        fac = mp.factorial(b) / (
            mp.power(4, k - a) * mp.factorial(k - a) * mp.factorial(b - 2 * (k - a))
        )
        check_eq(fac * mp.mpf(base), mp.mpf(val))

    out = {"dps": 50, "max_rel_err": mp.nstr(max_err, 6)}
    print(json.dumps(out))
    return out


if __name__ == "__main__":
    run_hp_check()
