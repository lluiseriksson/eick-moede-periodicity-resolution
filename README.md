# Proof of the Eick-Moede Periodicity Conjectures for Finite Nilpotent Associative Algebras and Sharp Coclass-2 Periods

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the paper (`paper/main.tex`, `paper/main.pdf`) and automated verification suite resolving the periodicity conjectures for coclass graphs of finite-dimensional nilpotent associative algebras over finite fields posed by B. Eick and T. Moede (*Exp. Math.* **26** (2017), 267 to 274; T. Moede, Ph.D. thesis, TU Braunschweig, 2016, Conjectures 1.13, 1.14, Remark 4.21, and Conjecture 4.31).

## Main Results

1. **Conjecture 1.13 & Remark 4.21 (Theorem 1.1):** Every maximal coclass tree $T$ in $\mathcal{G}_{\mathbb{F}_q}(r)$ ($q = p^f$, $r \ge 0$) of virtual depth $d_{\max} \le \min(u_L, u_R) \le r$ has root class at most $2r$ (for $r \ge 1$) and is virtually periodic with periodic root of class at most $c_0 = \max(2r, 2r + d_{\max} - 1)$ ($c_0 = 1$ for $r = 0$) and period dividing
   $$P(T) = p^{\lceil \log_p \max(1, d_{\max}) \rceil}(q - 1) \mid p^{\lceil \log_p \max(1, r) \rceil}(q - 1),$$
   exponentially sharpening the conjectured $p$-exponent bound $s \le r$ of Remark 4.21 to $s \le \lceil \log_p \max(1, d_{\max}) \rceil$.
2. **Conjecture 1.14 (Theorem 1.2):** All isomorphism classes of algebras in $T$ (and hence all finite-dimensional nilpotent associative $\mathbb{F}_q$-algebras of coclass $r$) are described completely and irredundantly by finitely many explicit parametrized $t$-presentations.
3. **Conjecture 4.31 / [EM17, Conjecture 5] (Theorem 1.3):** Exact virtual depth and exact minimal eventual period classification for all $q + 4$ maximal coclass trees in $\mathcal{G}_{\mathbb{F}_q}(2)$ (together with explicit closed-form branch sizes for all $q + 3$ trees other than $T_{(0,0,0)}$ for $c \ge 4$ at depth 1 and $c \ge 5$ at depth 2, and an exact orbit-stratum decomposition for $T_{(0,0,0)}$). Confirms the virtual-depth and minimal-period assertions of items (1)(a), (1)(b), (2)(a), and (2)(c) for all prime powers $q$, while **refuting and repairing item (2)(b)**: $T_{(0,0,1)}$ has exact minimal eventual period $\operatorname{odd}(q - 1)$ (smallest counterexample $q = 7$, minimal period $3$, witnessed by three pairwise non-isomorphic $11$-dimensional commutative $\mathbb{F}_7$-algebras of class $9$ in branch $\mathcal{B}_8$).

## Verification Layers

All four automated layers run in CI on every push and pull request:

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_parity.py
pytest -W error -v
cd lean && lake build
sha256sum -c SHA256SUMS
```

- `verify/verify_zero_float.py`: Strict zero-float AST `(0, 0, 0)` exact arithmetic verification (coclass 1, 2, 3, $\mathbb{F}_7$ associativity triples & orbits, Frobenius-Fermat matrix periodicity, $T_{23}$ over $\mathbb{F}_2$).
- `verify/hp_check.py`: 60-digit `mpmath` check (`HP_ALL_PASS`).
- `verify/check_tex_parity.py`: Parses live cells of Table 2, Example 4.3, $T_{23}$, and all 18 Lean theorem names in Appendix A of `paper/main.tex` against `verify/verification_certificate.json` and `lean/AuditAxioms.lean`.
- `tests/test_periodicity.py`: 7 `pytest -W error` unit tests including adversarial negative controls.
- `lean/EickMoedePeriodicity.lean` & `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization of 18 core theorems with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, and axioms contained in `{propext, Quot.sound}`.
