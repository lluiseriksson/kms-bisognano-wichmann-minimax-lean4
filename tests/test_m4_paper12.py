"""
Layer 2 Regression & Negative-Control Pytest Suite for M4 Paper #12.
Runs cleanly under: pytest -W error -v tests/
"""

import pathlib
import sys
import mpmath as mp
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_layer1_ast_zero_float_and_execution():
    vzf_path = ROOT / "src" / "verify_zero_float.py"
    assert vzf.check_ast_zero_float(vzf_path) == (0, 0, 0)
    vzf.main()


def test_theorem1_exact_zero_gap_and_factor_two():
    """Verify exact primal-dual zero gap and factor-of-2 affine vs linear separation."""
    vzf.verify_theorem1_duality_and_affine_factor()


def test_theorem2_zolotarev_equioscillation_and_strict_annulus_bound():
    """Verify Zolotarev-Jacobi equioscillation and strict bound B_{2m}(-tanh(s/2)) > R^{2m omega}."""
    mp.mp.dps = 50
    for th_deg in [15, 30, 45, 60]:
        th0 = mp.mpf(th_deg) * mp.pi / 180
        k = mp.cos(th0)
        kp = mp.sin(th0)
        a = mp.tan(mp.pi / 4 - th0 / 2)
        R = mp.exp(-mp.pi * mp.ellipk(kp**2) / (2 * mp.ellipk(k**2)))
        Ka = mp.ellipk(a**4)
        for m in [1, 3, 6]:
            ys = [a * mp.ellipfun("sn", (2 * j - 1) * Ka / (2 * m), a**4) for j in range(1, m + 1)]
            B0 = mp.fprod([y**2 for y in ys])
            th_ratio = mp.jtheta(2, 0, R ** (8 * m)) / mp.jtheta(3, 0, R ** (8 * m))
            assert abs(B0 - th_ratio) < mp.mpf("1e-42")
            assert B0 < 2 * R ** (2 * m)
            # Negative control: uniform nodes on [0, a] strictly lose to Zolotarev sup-norm for m >= 2
            if m >= 2:
                ys_unif = [a * (2 * j - 1) / (2 * m) for j in range(1, m + 1)]
                max_unif = max(
                    abs(mp.fprod([(t**2 - y**2) / (1 - (y * t) ** 2) for y in ys_unif]))
                    for t in [a * i / 80 for i in range(81)]
                )
                assert max_unif > B0


def test_theorem2_zero_cutoff_limit_identity():
    """Verify exact continuum zero-cutoff identity omega_0(pi/2 + is) = (4/pi) arctan(e^{-|s|})."""
    mp.mp.dps = 50
    for s in [mp.mpf("0.1"), mp.mpf("1.0"), mp.mpf("3.5")]:
        lhs = (2 / mp.pi) * mp.asin(mp.sech(s))
        rhs = (4 / mp.pi) * mp.atan(mp.exp(-s))
        assert abs(lhs - rhs) < mp.mpf("1e-45")


def test_theorem2_negative_control_monomial_suboptimal_pointwise():
    """Negative control: monomial u(z)^{2m} is strictly suboptimal pointwise vs Zolotarev B_{2m}(z)."""
    mp.mp.dps = 40
    th0 = mp.pi / 4
    a = mp.tan(mp.pi / 4 - th0 / 2)
    R = mp.exp(-mp.pi / 2)  # exact at self-dual theta_0 = pi/4!
    assert abs(R - mp.exp(-mp.pi * mp.ellipk(mp.mpf("0.5")) / (2 * mp.ellipk(mp.mpf("0.5"))))) < mp.mpf("1e-38")
    # Monomial rate on slit is ln(1/a) = ln(1 + sqrt(2)) ~ 0.8814 < ln(1/R) = pi/2 ~ 1.5708
    assert mp.log(1 / a) < mp.log(1 / R)
    # At s = 1, monomial effective pointwise exponent is ln(tanh(1/2)) / ln(a) > omega_{pi/4}(pi/2 + i)!
    # Larger exponent means SMALLER value (worse lower witness!) as eps -> 0.
    u1 = mp.tanh(mp.mpf("0.5"))
    mono_exp = mp.log(u1) / mp.log(a)
    omega1 = mp.ellipf(mp.asin(mp.sech(1)), mp.mpf("0.5")) / mp.ellipk(mp.mpf("0.5"))
    assert mono_exp > omega1 + mp.mpf("0.4")


def test_theorem3_phase_iv_universal_holder_exponent():
    """Verify Phase IV binomial finite-difference witness matches alpha(p, q) = 1 - p/((p-1)q)."""
    mp.mp.dps = 180
    # p = infty (compact support [-2, 2]), q = 2 (Gaussian sigma = 1) -> alpha = 1/2
    Omega, sigma, b = mp.mpf(2), mp.mpf(1), mp.mpf("0.8")
    n = 30
    h = Omega / n
    eps_n = mp.sinh(b * h / 2) ** (2 * n)
    smear_n = mp.fsum(
        [((-1) ** k) * mp.binomial(2 * n, n + k) * mp.exp(-mp.mpf("0.5") * (sigma * k * h) ** 2) for k in range(-n, n + 1)]
    ) / (mp.mpf(4) ** n)
    assert smear_n > 0
    alpha_emp = mp.log(smear_n) / mp.log(eps_n)
    assert mp.mpf("0.49") < alpha_emp < mp.mpf("0.53")


def test_theorem3_phase_iii_critical_defeats_all_power_laws():
    """Verify Phase III critical hyperbola (p=q=2) sub-polynomial scaling L / ln L."""
    mp.mp.dps = 180
    a, sigma, b = mp.mpf("0.5"), mp.mpf(1), mp.mpf("0.8")
    lam = mp.pi * mp.sqrt(a / 2) / sigma
    slopes = []
    for n in [15, 40, 80]:
        h = mp.sqrt(lam / (a * n))
        norm = mp.fsum([mp.binomial(2 * n, n + k) * mp.exp(a * (k * h) ** 2) for k in range(-n, n + 1)])
        eps_n = ((2 * mp.sinh(b * h / 2)) ** (2 * n)) / norm
        smear_n = (
            mp.fsum([((-1) ** k) * mp.binomial(2 * n, n + k) * mp.exp(-mp.mpf("0.5") * (sigma * k * h) ** 2) for k in range(-n, n + 1)])
            / norm
        )
        assert smear_n > 0
        slopes.append((-mp.log(smear_n)) / (-mp.log(eps_n)))
    # Effective power-law slope strictly decreases toward 0 as n grows!
    assert slopes[0] > slopes[1] > slopes[2] > 0


def test_theorem3_negative_control_subcritical_no_positive_holder():
    """Negative control: alpha(p, q) <= 0 iff 1/p + 1/q >= 1."""
    from fractions import Fraction

    for p, q in [(Fraction(3, 2), Fraction(2)), (Fraction(2), Fraction(2)), (Fraction(4), Fraction(4, 3))]:
        p_star = p / (p - 1)
        assert Fraction(1) / p + Fraction(1) / q >= 1
        assert Fraction(1) - p_star / q <= 0


def test_theorem4_clausen_catalan_self_dual_and_continuum_blowup():
    """Verify exact Clausen-Catalan self-dual ratio pi^2/(8G) and monotone continuum blowup."""
    mp.mp.dps = 50
    rho_sd = mp.pi**2 / (8 * mp.catalan)
    th45 = mp.pi / 4
    gz45 = mp.pi * mp.ellipk(mp.mpf("0.5")) / (2 * mp.ellipk(mp.mpf("0.5")))
    gu45 = (mp.clsin(2, 2 * th45) + mp.clsin(2, mp.pi - 2 * th45)) / (mp.pi - 2 * th45)
    assert abs(gz45 - mp.pi / 2) < mp.mpf("1e-45")
    assert abs(gu45 - 4 * mp.catalan / mp.pi) < mp.mpf("1e-45")
    assert abs(gz45 / gu45 - rho_sd) < mp.mpf("1e-45")

    # Verify strict monotonicity of rho_Runge(theta_0) decreasing in theta_0 on (0, pi/2)
    rhos = []
    for deg in [1, 5, 15, 30, 45, 60]:
        th = mp.mpf(deg) * mp.pi / 180
        gz = mp.pi * mp.ellipk(mp.sin(th) ** 2) / (2 * mp.ellipk(mp.cos(th) ** 2))
        gu = (mp.clsin(2, 2 * th) + mp.clsin(2, mp.pi - 2 * th)) / (mp.pi - 2 * th)
        rhos.append(gz / gu)
    for i in range(len(rhos) - 1):
        assert rhos[i] > rhos[i + 1] > 1


def test_theorem4_trigonometric_mobius_identity():
    """Verify |(u(theta) - u(phi))/(1 - conj(u(phi)) u(theta))| == |sin((theta-phi)/2)| / sin((theta+phi)/2)."""
    mp.mp.dps = 50
    for th in [mp.mpf("0.4"), mp.mpf("1.1"), mp.mpf("2.3")]:
        for ph in [mp.mpf("0.7"), mp.mpf("1.9"), mp.mpf("2.6")]:
            ut = 1j * mp.tan(th / 2 - mp.pi / 4)
            up = 1j * mp.tan(ph / 2 - mp.pi / 4)
            lhs = abs((ut - up) / (1 - mp.conj(up) * ut))
            rhs = abs(mp.sin((th - ph) / 2)) / mp.sin((th + ph) / 2)
            assert abs(lhs - rhs) < mp.mpf("1e-45")


def test_theorem1_asymmetric_threshold_negative_control():
    """Negative control: asymmetric K_W has K_theta in (0, 2), so eps = M0 fails factor-2 sharpness,
    whereas eps >= 2 M0 (or even subcone eps >= M0) achieves exact factor-2 sharpness."""
    mp.mp.dps = 40
    # Counterexample at beta=2, M0=1, eps=1, E={0.01}, Sigma={10}, W=psi=cosh(10):
    K_val = mp.exp(mp.mpf("9.9")) / mp.cosh(10)
    assert mp.mpf("1.8") < K_val < mp.mpf("2.0")
    # Homogeneous linear estimator T_lin(y) = y / K_val has risk eps / K_val < 1 = 2 R_aff
    assert 1 / K_val < mp.mpf("0.56") < 1
    # On even subcone, cosh((theta - beta/2)*omega) / cosh(beta*omega/2) <= 1 everywhere
    for th in [mp.mpf("0.01"), mp.mpf("0.5"), mp.mpf("1.0")]:
        assert mp.cosh((th - 1) * 10) / mp.cosh(10) <= 1


def test_theorem3_self_convolution_constant_cancellation():
    """Verify exact self-convolution exponent cancellation 2 * (2^{p-1})^{-1/(p-1)} == 1 for all p > 2."""
    mp.mp.dps = 50
    for p in [mp.mpf("2.5"), mp.mpf("3"), mp.mpf("4"), mp.mpf("6")]:
        factor = 2 * (mp.mpf(2) ** (p - 1)) ** (-1 / (p - 1))
        assert abs(factor - 1) < mp.mpf("1e-45")
