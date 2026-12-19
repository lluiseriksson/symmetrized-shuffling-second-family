"""Verify verbatim parity between paper/main.tex tables, verify_zero_float.py,
and lean/audit_axioms.log.

Also enforces repository hygiene rules on paper/main.tex:
- single \\documentclass declaration
- zero --, en-dash, or em-dash characters
- exact author string 'Lluis Eriksson' (no tilde)
- every declaration in lean/audit_axioms.log appears verbatim in tab:lean
- zero draft markers ('Wait:', 'Hold on', 'Aha!')
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def parse_tabular_rows(tex: str, label: str) -> list[list[str]]:
    pos = tex.find(f"\\label{{{label}}}")
    if pos == -1:
        raise AssertionError(f"Missing label {label}")
    mid = tex.find("\\midrule", pos)
    bot = tex.find("\\bottomrule", mid)
    block = tex[mid + len("\\midrule") : bot]
    rows: list[list[str]] = []
    for line in block.splitlines():
        line = line.strip()
        if not line or line.startswith("\\midrule"):
            continue
        if line.endswith("\\\\"):
            line = line[:-2].strip()
        cells = [c.strip() for c in re.split(r"(?<!\\)&", line)]
        rows.append(cells)
    return rows


def main() -> int:
    tex_path = ROOT / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")

    # Hygiene checks
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert r"\author{Lluis Eriksson}" in tex, "Author must be Lluis Eriksson (no tilde)"
    for bad in ("--", "\u2013", "\u2014"):
        if bad in tex:
            raise AssertionError(f"Forbidden dash {bad!r} found in paper/main.tex")
    for draft in ("Wait:", "Hold on", "Aha!", "???"):
        if draft in tex:
            raise AssertionError(f"Draft marker {draft!r} found in paper/main.tex")

    # Exact verification summary from verify_zero_float.py
    res = vzf.run_all()
    assert tuple(res["ast_audit"]) == (0, 0, 0)

    # Check Table tab:rsw8 against RSW_N8
    expected_rsw_rows = [
        ((8,), 0),
        ((7, 1), 1),
        ((6, 1, 1), 1),
        ((6, 2), 2),
        ((5, 1, 1, 1), 2),
        ((4, 1, 1, 1, 1), 2),
        ((3, 1, 1, 1, 1, 1), 3),
        ((2, 1, 1, 1, 1, 1, 1), 3),
        ((1,) * 8, 4),
    ]
    rows_rsw = parse_tabular_rows(tex, "tab:rsw8")
    assert len(rows_rsw) == len(expected_rsw_rows)
    for cells, (lam, a) in zip(rows_rsw, expected_rsw_rows):
        row = vzf.RSW_N8[lam]
        b = 8 - 2 * a
        assert cells[1] == f"$({a}, {b})$", f"tab:rsw8 (a,b) mismatch: {cells[1]} vs ({a}, {b})"
        for offset in range(3):
            if a + offset < len(row):
                want = row[a + offset]
                got = int(re.sub(r"[^0-9]", "", cells[2 + offset]))
                assert got == want, f"tab:rsw8 {lam} k={a+offset}: {got} != {want}"
            else:
                assert cells[2 + offset] == "N/A", f"tab:rsw8 {lam} k={a+offset}: expected N/A, got {cells[2 + offset]!r}"

    # Check Table tab:verify counts verbatim
    rows_v = parse_tabular_rows(tex, "tab:verify")
    expected_v_counts = [
        int(res["thm1_cases_n_le_6"]),
        int(res["thm2_cases_n_le_6"]),
        int(res["rsw_n8_kred_checks"]),
        int(res["thm3_direct_matchings_n_le_6"]),
        int(res["thm3_extra_sqrt_eq_ov_n7_n8"]),
        int(res["thm3_a2_closed_form_n4_to_10"]),
        int(res["thm4_direct_hook_matchings_n_le_6"]),
        int(res["pfaffian_checks_2a_le_6"]),
        int(res["hook_binomial_checks_n_le_10"]),
    ]
    assert len(rows_v) == len(expected_v_counts)
    for cells, want in zip(rows_v, expected_v_counts):
        got = int(re.sub(r"[^0-9]", "", cells[1]))
        assert got == want, f"tab:verify mismatch for {cells[0]}: {got} != {want}"

    # Check Lean audit_axioms.log parity (counts + verbatim names)
    audit_path = ROOT / "lean" / "audit_axioms.log"
    audit_lines = [l.strip() for l in audit_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    allowed = {
        "[propext]",
        "[Quot.sound]",
        "[propext, Quot.sound]",
        "[propext, Classical.choice, Quot.sound]",
    }
    counts: Counter[str] = Counter()
    audit_names: list[str] = []
    for line in audit_lines:
        m = re.search(r"'SymmetrizedShuffling\.([A-Za-z0-9_]+)'", line)
        assert m, f"Missing declaration name in audit line: {line}"
        audit_names.append(m.group(1))
        if "does not depend on any axioms" in line:
            counts["none"] += 1
        elif "depends on axioms: " in line:
            ax = line.split("depends on axioms: ", 1)[1].strip()
            assert ax in allowed, f"Unexpected axiom set: {line}"
            counts[ax] += 1
        else:
            raise AssertionError(f"Unrecognized audit line: {line}")

    rows_l = parse_tabular_rows(tex, "tab:lean")
    group_sum = sum(int(re.sub(r"[^0-9]", "", r[2])) for r in rows_l[:-1])
    total_cell = int(re.sub(r"[^0-9]", "", rows_l[-1][2]))
    assert group_sum == len(audit_lines) == total_cell, (
        f"tab:lean count mismatch: groups={group_sum}, audit={len(audit_lines)}, total={total_cell}"
    )

    # Verify every single audited Lean declaration appears verbatim in tab:lean
    lean_pos = tex.find(r"\label{tab:lean}")
    lean_end = tex.find(r"\end{table}", lean_pos)
    lean_block = tex[lean_pos:lean_end]
    listed = [s.replace(r"\_", "_") for s in re.findall(r"\\texttt\{([A-Za-z0-9\\_]+)\}", lean_block)]
    listed_set = set(listed)
    missing = [n for n in audit_names if n not in listed_set]
    assert not missing, f"Missing Lean decls in tab:lean: {missing}"
    assert f"{counts['none']} none" in lean_block
    assert f"{counts['[propext]']} \\texttt{{[propext]}}" in lean_block
    assert f"{counts['[propext, Quot.sound]']} \\texttt{{[propext, Quot.sound]}}" in lean_block
    assert f"{counts['[propext, Classical.choice, Quot.sound]']} \\texttt{{[propext, Classical.choice, Quot.sound]}}" in lean_block

    print(
        f"check_tex_parity PASS: {len(rows_rsw)} rsw8 rows, {len(rows_v)} verify rows, "
        f"{len(audit_names)} Lean decls ({counts['none']} none, {counts['[propext]']} propext, "
        f"{counts['[propext, Quot.sound]']} propext+Quot, {counts['[propext, Classical.choice, Quot.sound]']} full3)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
