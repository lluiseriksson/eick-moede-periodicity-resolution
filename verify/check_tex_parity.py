#!/usr/bin/env python3
"""Parse live tables and manifest entries in paper/main.tex and verify exact parity
against verify/verification_certificate.json and lean/AuditAxioms.lean."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT.joinpath("paper", "main.tex")
CERT_PATH = ROOT.joinpath("verify", "verification_certificate.json")
AUDIT_PATH = ROOT.joinpath("lean", "AuditAxioms.lean")


def parse_table_T001(tex: str) -> dict:
    m = re.search(
        r"\\label\{tab:T001-values\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, "Could not locate Table tab:T001-values in paper/main.tex"
    body = m.group(1).strip()
    parsed = {}
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        assert line.endswith(r"\\"), f"Unexpected table row format: {line}"
        cells = [c.strip() for c in line[:-2].split("&")]
        assert len(cells) == 5, f"Expected 5 cells, got {len(cells)}: {cells}"
        mq = re.fullmatch(r"\$\\F_\{?(\d+)\}?\$", cells[0])
        assert mq is not None, f"Could not parse field cell: {cells[0]}"
        q = int(mq.group(1))
        qm1 = int(cells[1].strip("$"))
        assert qm1 == q - 1, f"q-1 mismatch for q={q}: {qm1}"
        exact_period = int(cells[3].strip("$"))
        seq = [int(x.strip()) for x in cells[4].strip("$").split(",")]
        parsed[f"F_{q}"] = {
            "q": q,
            "period": exact_period,
            "d1_seq": seq,
        }
    return parsed


def parse_appendix_lean_theorems(tex: str) -> list:
    m = re.search(
        r"\\label\{app:lean\}.*?\\begin\{enumerate\}.*?\](.*?)\\end\{enumerate\}",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, "Could not locate Lean theorem list in Appendix A"
    items = re.findall(r"\\item\s+\\texttt\{([^}]+)\}", m.group(1))
    return [name.replace(r"\_", "_") for name in items]


def parse_audit_axioms(audit_text: str) -> list:
    return re.findall(r"#print\s+axioms\s+EickMoedePeriodicity\.(\w+)", audit_text)


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    audit_text = AUDIT_PATH.read_text(encoding="utf-8")

    # 1. Hygiene checks on paper/main.tex
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert all(ord(ch) <= 127 for ch in tex), "Non-ASCII character found in paper/main.tex"
    assert "Lluis Eriksson" in tex, "Canonical author name missing"
    assert "Lluís" not in tex and r"Llu\'is" not in tex, "Accented author name forbidden"
    for idx, line in enumerate(tex.splitlines(), 1):
        assert "--" not in line, f"Double dash found on line {idx}: {line}"

    # 2. Exact parity of Table 2 (T_(0,0,1)) against verification_certificate.json
    parsed_t2 = parse_table_T001(tex)
    cert_1b = cert["layer_1b_coclass2_all_fields"]
    assert set(parsed_t2.keys()) == set(cert_1b.keys()), (
        f"Field set mismatch: tex={sorted(parsed_t2.keys())} vs cert={sorted(cert_1b.keys())}"
    )
    for fk, row in sorted(parsed_t2.items()):
        c_row = cert_1b[fk]
        assert row["period"] == c_row["T001_period"], (
            f"Period mismatch for {fk}: tex={row['period']} vs cert={c_row['T001_period']}"
        )
        assert row["d1_seq"] == c_row["T001_d1"], (
            f"Sequence mismatch for {fk}: tex={row['d1_seq']} vs cert={c_row['T001_d1']}"
        )

    # 3. Exact parity of F_7 counterexample counts in Example 4.3
    cert_1a = cert["layer_1a_T001_F7_counterexample"]
    assert cert_1a["6"]["non_mainline_children"] == 3
    assert cert_1a["7"]["non_mainline_children"] == 3
    assert cert_1a["8"]["non_mainline_children"] == 7
    assert "N_6^{(1)}(T_{(0,0,1)}) = 1 + 1 + 1 = 3" in tex
    assert "N_7^{(1)}(T_{(0,0,1)}) = 1 + 1 + 1 = 3" in tex
    assert "N_8^{(1)}(T_{(0,0,1)}) = 1 + 3 + 3 = 7" in tex

    # 4. Exact parity of coclass-3 T_23 over F_2
    cert_1d = cert["layer_1d_coclass3_T23_F2"]
    for c_str, entry in cert_1d.items():
        c = int(c_str)
        expected = (3, 5, 8) if c % 2 == 0 else (3, 8, 13)
        assert (entry["d1"], entry["d2"], entry["d3"]) == expected
    assert "(N_c^{(1)}, N_c^{(2)}, N_c^{(3)}) = (3, 5, 8)" in tex
    assert "(3, 8, 13)" in tex

    # 5. Exact 1-to-1 parity of all 18 Lean theorems in Appendix A vs lean/AuditAxioms.lean
    tex_theorems = parse_appendix_lean_theorems(tex)
    audit_theorems = parse_audit_axioms(audit_text)
    assert len(tex_theorems) == 18, f"Expected 18 Lean theorems in Appendix A, got {len(tex_theorems)}"
    assert tex_theorems == audit_theorems, (
        f"Lean theorem list mismatch:\n  tex={tex_theorems}\n  audit={audit_theorems}"
    )

    print(
        f"TEX_PARITY_ALL_PASS | fields={len(parsed_t2)} | lean_theorems={len(tex_theorems)}"
    )


if __name__ == "__main__":
    main()
