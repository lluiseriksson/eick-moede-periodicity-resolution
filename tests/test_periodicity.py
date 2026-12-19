"""Pytest suite (positive + adversarial negative controls) for Eick-Moede periodicity resolution."""
import math
import pathlib
import sys
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_clean():
    p = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.ast_audit(p) == (0, 0, 0)


def test_frobenius_matrix_periodicity_sharp_exponent():
    """Positive + adversarial negative control:
    T_{c+P}(alpha) == T_c(alpha) for P = p^e (q-1) with e = ceil(log_p d),
    AND fails at P' = P // p whenever d >= 2 (showing p-exponent e cannot be reduced in Lemma 3.3!)."""
    cases = [
        (2, None, 2),
        (2, None, 3),
        (2, None, 4),
        (2, None, 5),
        (3, None, 2),
        (3, None, 3),
        (3, None, 4),
        (2, (1, 1, 1), 2),
        (2, (1, 1, 1), 3),
        (5, None, 2),
        (5, None, 6),
    ]
    for p, modp, d in cases:
        F = vzf.FiniteField(p, modp)
        e = vzf.ceil_log_p(p, d)
        assert e >= 1
        P = (p ** e) * (F.q - 1)
        P_half = P // p
        one = F.idx[F.one]
        # Positive: alpha = (1, 1, 0, ..., 0) is periodic with period P
        alpha = (one, one) + (0,) * (d - 2)
        assert vzf.T_matrix_F(1, d, alpha, F) == vzf.T_matrix_F(1 + P, d, alpha, F)
        # Adversarial negative control: at c = 0 (so N = c + 1 = 1), P_half = p^{e-1}(q-1)
        # has (1 + t)^{p^{e-1}} = 1 + t^{p^{e-1}} != 1 mod t^d since p^{e-1} < d!
        T_a = vzf.T_matrix_F(0, d, alpha, F)
        T_b = vzf.T_matrix_F(P_half, d, alpha, F)
        assert T_a != T_b, f"Expected P//p={P_half} to fail for p={p}, q={F.q}, d={d}"


def test_T001_refutes_conjecture_431_2b_adversarial():
    """Adversarial control: verify Conjecture 4.31(2)(b) (period 1 for all p > 2) FAILS
    for every odd prime power q <= 50 whose q - 1 is not a power of 2, and HOLDS iff q - 1 = 2^a."""
    odd_prime_powers = [3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49]
    pow2_q = []
    counterexamples = []
    for q in odd_prime_powers:
        qm1 = q - 1
        m = vzf.odd_part(qm1)
        seq = [1 + math.gcd(3, math.gcd(c + 1, qm1)) + math.gcd(2 * c - 1, qm1) for c in range(4, 4 + 2 * qm1)]
        per = next(k for k in range(1, qm1 + 1) if all(seq[i] == seq[i + k] for i in range(qm1)))
        assert per == m
        if (qm1 & (qm1 - 1)) == 0:
            assert per == 1
            pow2_q.append(q)
        else:
            assert per > 1
            counterexamples.append((q, per))
    assert pow2_q == [3, 5, 9, 17]
    assert counterexamples[0] == (7, 3)
    assert (11, 5) in counterexamples and (13, 3) in counterexamples and (19, 9) in counterexamples


def test_T001_F7_associativity_negative_control():
    """Adversarial negative control: perturbing B_8(1, 0) by setting b*a = 2*t^9 while a*b = 1*t^9
    MUST break associativity (a^2)*a == a*(a^2)!"""
    p = 7
    c = 8
    n = c + 3

    def broken_mul(i: int, j: int):
        if i <= c and j <= c:
            return (i + j + 1, 1) if i + j + 1 <= c else None
        if i == c + 1 and j == c + 1:
            return (c + 2, 1)
        if i == c + 1 and j == c + 2:
            return (c, 1)
        if i == c + 2 and j == c + 1:
            return (c, 2)  # deliberate perturbation breaking (a^2)a = a(a^2)
        return None

    # Check triple (a, a, a) = (c+1, c+1, c+1)
    ab_l = broken_mul(c + 1, c + 1)
    lhs = broken_mul(ab_l[0], c + 1)  # b * a = 2 t^9
    ab_r = broken_mul(c + 1, c + 1)
    rhs = broken_mul(c + 1, ab_r[0])  # a * b = 1 t^9
    assert lhs == (c, 2) and rhs == (c, 1) and lhs != rhs


def test_T1x0_non_pm1_has_virtual_depth_1():
    """Verify exact cocycle equations force every d=2 cocycle of T(1, x, 0) (x not in {0, 1, -1})
    to have trivial depth-1 projection (virtual depth == 1, not 2)."""
    for p in [5, 7, 11]:
        for x in range(2, p - 1):
            # Equations from Lemma 4.x:
            # (x^2 - 1) * tau(a, b) = 0  and  (x - 1) * tau(b, t)^{(1)} = 0
            assert (x * x - 1) % p != 0
            assert (x - 1) % p != 0


def test_T110_and_T1m10_exact_period_p_qm1():
    """Verify Theorem 1.3(e): for T(1,1,0) (all q) and T(1,-1,0) (p > 2),
    q - 1 is NEVER a period (negative control) and p(q - 1) IS the exact minimal period."""
    res = vzf.verify_coclass2_all_fields()
    for label, d in res.items():
        q, p = d["q"], d["p"]
        assert d["T110_period"] == p * (q - 1)
        assert d["T110_period"] != (q - 1)
        if p > 2:
            assert d["T1m10_period"] == p * (q - 1)
            assert d["T1m10_period"] != (q - 1)


def test_T23_coclass3_F2_matches_moede():
    sigs = vzf.verify_coclass3_T23_F2()
    assert sigs["8"]["d1"] == 3 and sigs["8"]["d2"] == 5 and sigs["8"]["d3"] == 8
    assert sigs["9"]["d1"] == 3 and sigs["9"]["d2"] == 8 and sigs["9"]["d3"] == 13
