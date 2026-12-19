# Exact Reduction and Closed-Form Eigenvalues for the Second Symmetrized Shuffling Family on $\mathfrak{S}_n$

Author: Lluis Eriksson  
License: MIT

This repository contains the paper source, exact zero-float verification suite, high-precision `mpmath` numerical cross-checks, LaTeX table parity checker, and Pure-`Init` Lean 4.36.0 formalization accompanying our partial resolution of Problem `prob:second-family-eigenvalues` of Reiner, Saliola, and Welker (*Mem. Amer. Math. Soc.* 228 (2014), no. 1072, arXiv:1102.2460v2).

## Main Results

1. **Theorem 1 (Adjacent-Matching Trace Identity):** For all $n \ge 0$, $0 \le j \le \lfloor n/2 \rfloor$, and $\lambda \vdash n$, $E_\lambda(\sigma_0) = 2^j j!(n-2j)!$ if $\operatorname{oddcols}(\lambda) = n - 2j$ and $0$ otherwise.
2. **Theorem 2 (Universal $k$-Reduction & General Positivity):** For every partition $\lambda \vdash n$ ($b = \operatorname{oddcols}(\lambda)$, $a = (n-b)/2$) and all $0 \le k \le \lfloor n/2 \rfloor$, $\gamma_{(2^k,1^{n-2k}),\lambda}$ vanishes for $k < a$ and equals $\frac{b!}{4^{k-a}(k-a)!(b-2(k-a))!} \gamma_{(2^a,1^b),\lambda}$ for $k \ge a$, where $\gamma_{(2^a,1^b),\lambda} = \frac{d_\lambda}{2^a n!}\sum_\sigma E_\lambda(\sigma)^2 > 0$.
3. **Theorem 3 (All Two-Row Partitions):** Exact square-root generating function and set-partition overlap expansion for $E_{(n-a,a)}(\sigma)$, strict matching-level positivity $E_{(n-a,a)}(\sigma) \ge 2^a a!(n-2a)! > 0$, and explicit closed forms for $a = 0, 1, 2$ (including $\gamma_{(2^2,1^{n-4}),(n-2,2)} = 2(n-4)!\frac{5n-8}{3}\binom{n+1}{5}$ for $n \ge 4$).
4. **Theorem 4 (All Hook Partitions):** Exact matching-level depth formulas and manifestly positive closed forms for all odd hooks $a!\,b!\binom{n+1}{2a+1}$ and all even hooks $a!\,(b-1)!\binom{n}{2a+1}$, plus the Pfaffian identity $\operatorname{Pf}(J_T^{(u)}) = (-1)^{|T \cap [1, u-1]|}$.

## Verification Layers

- `scripts/verify_zero_float.py`: exact `int`/`Fraction` checks with self-AST audit `(0, 0, 0)`.
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check (`max_rel_err = 3.60511e-49`; numerical verification only, not proof of exactness).
- `tests/test_shuffling.py`: 9 pytest checks run under `pytest -W error`.
- `scripts/check_tex_parity.py`: verbatim table parity and formatting checks on `paper/main.tex`.
- `lean/`: Pure-`Init` Lean 4.36.0 (`warningAsError = true`, no Mathlib, no `sorry`, no `native_decide`) containing 69 audited declarations (31 no axioms, 8 `[propext]`, 10 `[propext, Quot.sound]`, 20 `[propext, Classical.choice, Quot.sound]`), verified by `lake env leanchecker --fresh SymmetrizedShuffling`.

## Reproduce

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error
python scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh SymmetrizedShuffling
```
