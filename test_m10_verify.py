"""Pytest suite for Mission #10 AST-audited zero-float exact-Q verification."""

import os
from fractions import Fraction
import verify_m10_zero_float as vm10


def test_ast_zero_float():
    assert vm10.audit_zero_float_ast(os.path.abspath(vm10.__file__)) == (0, 0, [])


def test_pi_and_sqrt_brackets():
    pi_lo, pi_hi = vm10.pi_interval()
    assert Fraction(314159265, 100000000) < pi_lo < pi_hi < Fraction(314159266, 100000000)
    s2_lo, s2_hi = vm10.sqrt_interval(Fraction(2), Fraction(2), digits=10)
    assert s2_lo * s2_lo <= 2 <= s2_hi * s2_hi


def test_exact_degree_all_d_theorem():
    res = vm10.verify_exact_degree_theorem()
    assert res["excess_F1_ub"] < Fraction(74, 100)
    assert res["val_F2_at_0"] > 0
    assert res["val_F2_at_1_over_16"] > 0


def test_approx_degree_one_third_all_d_theorem():
    res = vm10.verify_approx_degree_one_third()
    assert res["excess_F1_ub"] < Fraction(155, 100)


def test_negative_control_rejects_false_bound():
    pi_lo, pi_hi = vm10.pi_interval()
    s2_lo, s2_hi = vm10.sqrt_interval(Fraction(2), Fraction(2), digits=10)
    rad_lo = Fraction(7) - 2 * s2_hi
    sr_lo, _ = vm10.sqrt_interval(rad_lo, Fraction(7) - 2 * s2_lo, digits=10)
    sc_lo = (s2_lo - 1 + sr_lo) / pi_hi
    c_lo = sc_lo * sc_lo
    # Negative control: c* is strictly greater than 6/pi^2 (~0.60793)
    assert c_lo > Fraction(6) / (pi_lo * pi_lo)
