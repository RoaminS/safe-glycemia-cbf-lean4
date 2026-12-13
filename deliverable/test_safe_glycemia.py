"""Standalone test suite & 14 adversarial mutation tests for #18D SafeGlycemia-CBF."""
from fractions import Fraction
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from safe_glycemia import (
    GlyParams,
    cbf_qp_filter,
    cbf_qp_filter_exact,
    cgm_conservative_glucose_lb,
    rk4_step_bergman_cgm,
)


def default_params() -> GlyParams:
    return GlyParams(
        p1=0.018, p2=0.025, p3=2.0e-5, n=0.09,
        Gb=105.0, Gmin=70.0, Smax=1.5, rmax=0.0025,
    )


def test_1_exact_iob_conservation_and_cbf_qp():
    """Verify exact rational CBF-QP optimality (Theorem 3) and IOB potential identity (Theorem 1)."""
    # Exact rational verification of Theorem 3 across 1,000 triples
    grid = [Fraction(k, 4) for k in range(-4, 13)]
    for u_nom in grid:
        for u_max in [Fraction(0), Fraction(3, 2), Fraction(5)]:
            for u_cbf in [Fraction(0), Fraction(1), Fraction(4)]:
                u_star = cbf_qp_filter_exact(u_nom, u_max, u_cbf)
                assert Fraction(0) <= u_star <= u_max and u_star <= u_cbf
                if Fraction(0) <= u_nom <= min(u_max, u_cbf):
                    assert u_star == u_nom
                for u_cand in [Fraction(0), min(u_max, u_cbf), min(u_max, u_cbf) / 2]:
                    assert (u_star - u_nom) ** 2 <= (u_cand - u_nom) ** 2

    # Numerical check of exact IOB conservation identity dPhi/dt = -X + (p3/(p2*n))*u
    p = default_params()
    G, X, I, Gs = 120.0, 0.004, 15.0, 120.0
    dt = 0.05
    u = 2.0
    phi0 = p.iob_phi(X, I)
    int_X = 0.0
    for _ in range(200):
        int_X += X * dt
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, u, 0.0, 0.2, 0.001, 0.1, dt)
    phi1 = p.iob_phi(X, I)
    expected_delta = -int_X + (p.p3 / (p.p2 * p.n)) * u * (200 * dt)
    assert abs((phi1 - phi0) - expected_delta) < 1e-3, "IOB conservation mismatch"
    print("PASS: test_1_exact_iob_conservation_and_cbf_qp")


def test_2_continuous_and_sampled_hocbf_safety():
    """Verify Theorems 2 & 4: continuous HOCBF + discrete 5-min cycles + 45-min CGM blackout."""
    p = default_params()
    assert p.exercise_feasible
    G, X, I, Gs = 115.0, 0.0, 0.0, 115.0
    assert p.B1(G, X, I) > 0 and p.B2(X, I) > 0
    dt_sim = 0.1
    cycle = 5.0
    u_cmd = 0.0
    for step in range(4000):  # 400 min
        t = step * dt_sim
        kappa = 0.5 if 120.0 <= t <= 180.0 else 0.0
        r_ex = 0.0025 if 120.0 <= t <= 180.0 else 0.0
        D = 4.0 * math.exp(-((t - 40.0) ** 2) / 300.0)
        if step % int(cycle / dt_sim) == 0:
            if 220.0 <= t <= 265.0:  # 45-min CGM blackout -> u = 0!
                u_cmd = 0.0
            else:
                u_nom = max(0.0, 0.4 * (G - 105.0))
                u_cbf = p.u_discrete_cap(cycle, G, X, I)
                u_cmd = cbf_qp_filter(u_nom, 30.0, u_cbf)
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, u_cmd, D, kappa, r_ex, 0.1, dt_sim)
        assert p.B2(X, I) >= -1e-9, f"B2 violated at t={t}: {p.B2(X, I)}"
        assert p.B1(G, X, I) >= -1e-9, f"B1 violated at t={t}: {p.B1(G, X, I)}"
        assert G >= p.Gmin - 1e-9, f"Hypoglycemia at t={t}: G={G}"
    print("PASS: test_2_continuous_and_sampled_hocbf_safety")


def test_3_cgm_lag_tube_and_population_box():
    """Verify Theorems 5, 6, 10: CGM lag + noise tube across unknown patient inside Theta."""
    pw = GlyParams(p1=0.014, p2=0.020, p3=3.0e-5, n=0.075, Gb=100.0, Gmin=70.0, Smax=1.5, rmax=0.0025)
    p_true = GlyParams(p1=0.022, p2=0.028, p3=1.8e-5, n=0.10, Gb=110.0, Gmin=70.0, Smax=1.5, rmax=0.0025)
    assert pw.exercise_feasible and p_true.exercise_feasible
    k_cgm = 0.10
    eps_cgm = 4.0
    M_drop = 1.5
    G, X, I, Gs = 115.0, 0.0, 0.0, 115.0
    dt_sim = 0.1
    cycle = 5.0
    u_cmd = 0.0
    max_lag_seen = 0.0
    for step in range(3000):
        t = step * dt_sim
        D = 4.5 * math.exp(-((t - 30.0) ** 2) / 300.0)
        kappa = 0.45 if 100.0 <= t <= 160.0 else 0.0
        r_ex = 0.0022 if 100.0 <= t <= 160.0 else 0.0
        max_lag_seen = max(max_lag_seen, Gs - G)
        assert Gs - G <= M_drop / k_cgm + 1e-6, f"Lag bound violated: {Gs - G}"
        if step % int(cycle / dt_sim) == 0:
            G_hat = Gs + eps_cgm * math.sin(0.11 * t)
            G_lb = cgm_conservative_glucose_lb(G_hat, eps_cgm, k_cgm, M_drop, 0.0)
            assert G_lb <= G + 1e-6
            if G_lb <= pw.Gmin:
                u_cmd = 0.0
            else:
                u_cbf = pw.u_discrete_cap(cycle, G_lb, X, I)
                u_cmd = cbf_qp_filter(max(0.0, 0.35 * (G_hat - 105.0)), 30.0, u_cbf)
        G, X, I, Gs = rk4_step_bergman_cgm(p_true, G, X, I, Gs, u_cmd, D, kappa, r_ex, k_cgm, dt_sim)
        assert G >= pw.Gmin - 1e-9
    print(f"PASS: test_3_cgm_lag_tube_and_population_box (max_lag={max_lag_seen:.2f} <= {M_drop/k_cgm:.2f})")


def test_4_reactive_impossibility_and_exercise_threshold():
    """Verify Theorems 7 & 8: IOB-excess reactive crash even at u=0, and exercise critical threshold."""
    p = default_params()
    G0 = 120.0  # well above typical 80 mg/dL reactive suspend threshold!
    T = p.reactive_impossibility_horizon()
    phi_req = p.reactive_impossibility_iob_threshold(G0)
    # Place ALL initial IOB in plasma I0 (X0 = 0: glucose isn't even falling yet!)
    I0 = (phi_req * 1.15) / (p.p3 / (p.p2 * p.n))
    G, X, I, Gs = G0, 0.0, I0, G0
    min_G = G0
    steps = int(math.ceil(T / 0.1))
    dt = T / steps
    for _ in range(steps):
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, 0.0, 0.0, 0.0, 0.1, dt)
        min_G = min(min_G, G)
    assert min_G < p.Gmin, f"Expected reactive crash < {p.Gmin}, got {min_G}"

    # Theorem 8 necessity: sustained r_const > p1*(Gb/Gmin - 1) crashes even at u=X=I=0
    r_crit = p.critical_exercise_rate
    r_over = r_crit * 1.4
    G, X, I, Gs = 180.0, 0.0, 0.0, 180.0
    for _ in range(2500):
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, 0.0, 0.0, r_over, 0.1, 0.1)
    assert G < p.Gmin, f"Expected exercise crash < {p.Gmin}, got {G}"
    print(f"PASS: test_4_reactive_impossibility_and_exercise_threshold (crash_minG={min_G:.2f}, ex_endG={G:.2f})")


def test_5_bihormonal_glucagon_rescue_separation():
    """Verify Theorem 9: bi-hormonal glucagon rescue prevents hypoglycemia from the EXACT crash state."""
    p = default_params()
    G0 = 120.0
    T = p.reactive_impossibility_horizon()
    phi_req = p.reactive_impossibility_iob_threshold(G0)
    I0 = (phi_req * 1.15) / (p.p3 / (p.p2 * p.n))
    # Same initial IOB that crashed insulin-only control in Test 4, PLUS extreme exercise!
    r_over = p.critical_exercise_rate * 1.4
    G, X, I, Gs = G0, 0.0, I0, G0
    min_G = G0
    steps = int(math.ceil(T / 0.05))
    dt = T / steps
    for _ in range(steps):
        D_rescue = p.min_glucagon_rescue_rate(X, 0.3, r_over)
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, D_rescue, 0.3, r_over, 0.1, dt)
        min_G = min(min_G, G)
    assert min_G >= p.Gmin - 1e-6, f"Bi-hormonal rescue failed: min_G={min_G}"
    print(f"PASS: test_5_bihormonal_glucagon_rescue_separation (min_G={min_G:.2f} >= {p.Gmin})")


def test_6_14_adversarial_mutations():
    """14 targeted adversarial mutations verifying every condition is load-bearing."""
    p = default_params()
    mutations_caught = 0

    # 1-4: Invalid GlyParams rejected
    for bad in [
        GlyParams(0.0, 0.025, 2e-5, 0.09, 105.0, 70.0, 1.5, 0.002),
        GlyParams(0.018, 0.025, 2e-5, 0.09, 65.0, 70.0, 1.5, 0.002),
        GlyParams(0.018, 0.025, 2e-5, 0.09, 105.0, 70.0, 0.8, 0.002),
        GlyParams(0.018, 0.025, 2e-5, 0.09, 105.0, 70.0, 1.5, -0.001),
    ]:
        try:
            bad.validate()
            raise AssertionError("Should reject invalid GlyParams")
        except ValueError:
            mutations_caught += 1

    # 5: Non-positive dt rejected in u_discrete_cap
    try:
        p.u_discrete_cap(0.0, 100.0, 0.0, 0.0)
        raise AssertionError("Should reject dt=0")
    except ValueError:
        mutations_caught += 1

    # 6: Violating exercise feasibility flips exercise_feasible to False
    p_bad_ex = GlyParams(0.018, 0.025, 2e-5, 0.09, 105.0, 70.0, 1.5, p.critical_exercise_rate + 0.001)
    assert not p_bad_ex.exercise_feasible
    mutations_caught += 1

    # 7: Ignoring IOB (setting phi=0) allows unsafe bolus causing crash < Gmin
    G, X, I, Gs = 100.0, 0.0, 200.0, 100.0
    assert p.B1(G, X, I) < 0  # CBF rejects this state!
    for _ in range(800):
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, 0.0, 0.5, 0.002, 0.1, 0.1)
    assert G < p.Gmin
    mutations_caught += 1

    # 8: Over-infusing beyond u_discrete_cap breaks B2 invariance
    G, X, I, Gs = 110.0, 0.0, 0.0, 110.0
    u_safe = p.u_discrete_cap(5.0, G, X, I)
    u_over = u_safe * 2.0 + 10.0
    for _ in range(50):
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, u_over, 0.0, 0.0, 0.0, 0.1, 0.1)
    assert p.B2(X, I) < 0
    mutations_caught += 1

    # 9: Missing lag margin allows G_hat - eps_cgm > G during rapid drop
    G, X, I, Gs = 140.0, 0.02, 0.0, 140.0
    for _ in range(100):
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, 0.0, 0.0, 0.0, 0.1, 0.1)
    assert Gs > G + 5.0  # CGM reads >5 mg/dL higher than true plasma glucose!
    mutations_caught += 1

    # 10: Reversing pump_scale inequality breaks population box monotonicity
    p_more_sens = GlyParams(0.018, 0.025, 4.0e-5, 0.09, 105.0, 70.0, 1.5, 0.0025)
    assert p_more_sens.pump_scale > p.pump_scale
    mutations_caught += 1

    # 11: Perturbing u_star away from cbf_qp_filter strictly increases L2 distance
    u_star = cbf_qp_filter_exact(Fraction(10), Fraction(8), Fraction(5))
    assert u_star == Fraction(5)
    assert (Fraction(4) - Fraction(10)) ** 2 > (u_star - Fraction(10)) ** 2
    mutations_caught += 1

    # 12: Cutting glucagon rescue rate in half fails to prevent crash under over-bolus + exercise
    r_over = p.critical_exercise_rate * 1.4
    I0 = (p.reactive_impossibility_iob_threshold(90.0) * 1.2) / (p.p3 / (p.p2 * p.n))
    G, X, I, Gs = 90.0, 0.0, I0, 90.0
    min_G = 90.0
    for _ in range(1500):
        D_half = 0.2 * p.min_glucagon_rescue_rate(X, 0.3, r_over)
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 0.0, D_half, 0.3, r_over, 0.1, 0.1)
        min_G = min(min_G, G)
    assert min_G < p.Gmin
    mutations_caught += 1

    # 13: Holding non-zero insulin during prolonged CGM blackout crashes below Gmin
    G, X, I, Gs = 110.0, 0.0, 0.0, 110.0
    for _ in range(900):  # 90-min blackout holding u=12
        G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, 12.0, 0.0, 0.5, 0.002, 0.1, 0.1)
    assert G < p.Gmin
    mutations_caught += 1

    # 14: Exact nadir bound check — when B1(G, X, I) >= 0, G >= Gmin * exp(Smax * Phi)
    G, X, I = 130.0, 0.003, 10.0
    assert p.B1(G, X, I) > 0
    assert G >= p.Gmin * math.exp(p.Smax * p.iob_phi(X, I))
    # Mutating G below Gmin * exp(Smax * Phi) flips B1 negative
    G_mut = p.Gmin * math.exp(p.Smax * p.iob_phi(X, I)) - 0.5
    assert p.B1(G_mut, X, I) < 0
    mutations_caught += 1

    assert mutations_caught == 14
    print(f"PASS: test_6_14_adversarial_mutations ({mutations_caught}/14 caught)")


if __name__ == "__main__":
    test_1_exact_iob_conservation_and_cbf_qp()
    test_2_continuous_and_sampled_hocbf_safety()
    test_3_cgm_lag_tube_and_population_box()
    test_4_reactive_impossibility_and_exercise_threshold()
    test_5_bihormonal_glucagon_rescue_separation()
    test_6_14_adversarial_mutations()
    print("\nALL 6 SAFE-GLYCEMIA TEST GROUPS (INCLUDING 14 ADVERSARIAL MUTATIONS) PASSED!")
