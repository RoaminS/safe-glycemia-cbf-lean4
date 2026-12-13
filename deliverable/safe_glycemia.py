"""SafeGlycemia-CBF: Closed-Form IOB-Compensated Control Barrier Filter for Artificial Pancreas Models.

Pure Python (standard library only). Implements the exact mathematical barrier functions,
closed-form unilateral CBF-QP safety filter, discrete sampled-data & CGM-dropout ceiling,
interstitial CGM lag/noise lower bound, population-box worst-case parameters, reactive-suspend
impossibility threshold, critical exercise threshold, and bi-hormonal glucagon rescue bound
formalized in Lean 4 (SafeGlycemia, 10 theorems).

Mathematical ODE research software only — no clinical validation or medical advice is claimed.
"""
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Tuple


@dataclass(frozen=True)
class GlyParams:
    p1: float      # glucose effectiveness (min^-1)
    p2: float      # remote insulin clearance (min^-1)
    p3: float      # plasma-to-remote insulin gain ((mU/L)^-1 min^-2)
    n: float       # plasma insulin clearance (min^-1)
    Gb: float      # basal equilibrium glucose (mg/dL)
    Gmin: float    # hypoglycemia safety floor (mg/dL)
    Smax: float    # max unannounced exercise insulin-sensitivity multiplier (>= 1)
    rmax: float    # max non-insulin exercise glucose uptake (min^-1, >= 0)

    def validate(self) -> None:
        if not (self.p1 > 0 and self.p2 > 0 and self.p3 > 0 and self.n > 0):
            raise ValueError("Kinetic rates p1, p2, p3, n must be strictly positive")
        if not (0 < self.Gmin < self.Gb):
            raise ValueError("Require 0 < Gmin < Gb")
        if not (self.Smax >= 1.0 and self.rmax >= 0.0):
            raise ValueError("Require Smax >= 1 and rmax >= 0")

    @property
    def Geq(self) -> float:
        return (self.p1 / (self.p1 + self.rmax)) * self.Gb

    @property
    def exercise_feasible(self) -> bool:
        return self.Gmin < self.Geq

    @property
    def critical_exercise_rate(self) -> float:
        return self.p1 * (self.Gb / self.Gmin - 1.0)

    @property
    def pump_scale(self) -> float:
        return self.Smax * (self.p3 / (self.p2 * self.n))

    def iob_phi(self, X: float, I: float) -> float:
        return X / self.p2 + (self.p3 / (self.p2 * self.n)) * I

    def B1(self, G: float, X: float, I: float) -> float:
        if G <= 0.0:
            return -math.inf
        return math.log(G / self.Gmin) - self.Smax * self.iob_phi(X, I)

    def B2(self, X: float, I: float) -> float:
        return math.log(self.Geq / self.Gmin) - self.Smax * self.iob_phi(X, I)

    def u_cap(self, lam2: float, X: float, I: float) -> float:
        return (self.p2 * self.n / self.p3) * (X + (lam2 / self.Smax) * self.B2(X, I))

    def u_nadir(self, lam1: float, G: float, X: float, I: float) -> float:
        return (self.p2 * self.n / (self.Smax * self.p3)) * (
            self.p1 * (self.Gb / G - 1.0) - self.rmax + lam1 * self.B1(G, X, I)
        )

    def u_discrete_cap(self, dt: float, G: float, X: float, I: float) -> float:
        if dt <= 0.0:
            raise ValueError("Cycle duration dt must be strictly positive")
        margin = min(self.B1(G, X, I), self.B2(X, I))
        return max(0.0, margin / (self.pump_scale * dt))

    def predictive_nadir_lower_bound(self, G: float, X: float, I: float) -> float:
        return G * math.exp(-self.Smax * self.iob_phi(X, I))

    def min_glucagon_rescue_rate(self, X: float, kappa: float, r_ex: float) -> float:
        return max(0.0, ((1.0 + kappa) * X + r_ex) * self.Gmin - self.p1 * (self.Gb - self.Gmin))

    def reactive_impossibility_horizon(self) -> float:
        return math.log(4.0) / min(self.p2, self.n / 2.0)

    def reactive_impossibility_iob_threshold(self, G0: float) -> float:
        T = self.reactive_impossibility_horizon()
        return 2.0 * (math.log(G0 / self.Gmin) + self.p1 * (self.Gb / self.Gmin - 1.0) * T)


def cbf_qp_filter(u_nom: float, u_max: float, u_cbf: float) -> float:
    """Exact L2 projection of u_nom onto [0, min(u_max, u_cbf)] (Theorem 3)."""
    return max(0.0, min(u_nom, min(u_max, u_cbf)))


def cbf_qp_filter_exact(u_nom: Fraction, u_max: Fraction, u_cbf: Fraction) -> Fraction:
    """Exact rational L2 projection for zero-rounding arithmetic certification."""
    return max(Fraction(0), min(u_nom, min(u_max, u_cbf)))


def cgm_conservative_glucose_lb(
    G_hat: float, eps_cgm: float, k_cgm: float, M_drop: float, init_lag: float = 0.0
) -> float:
    """Exact lower bound on true plasma glucose from noisy delayed CGM (Theorem 5)."""
    d_lag = max(init_lag, M_drop / k_cgm)
    return G_hat - eps_cgm - d_lag


def rk4_step_bergman_cgm(
    p: GlyParams,
    G: float,
    X: float,
    I: float,
    Gs: float,
    u: float,
    D: float,
    kappa: float,
    r_ex: float,
    k_cgm: float,
    dt: float,
) -> Tuple[float, float, float, float]:
    """Fourth-order Runge-Kutta step for the 4-ODE Bergman + interstitial CGM system."""
    def rhs(g: float, x: float, i: float, gs: float) -> Tuple[float, float, float, float]:
        dg = p.p1 * (p.Gb - g) - ((1.0 + kappa) * x + r_ex) * g + D
        dx = -p.p2 * x + p.p3 * i
        di = -p.n * i + u
        dgs = k_cgm * (g - gs)
        return dg, dx, di, dgs

    k1 = rhs(G, X, I, Gs)
    k2 = rhs(G + 0.5 * dt * k1[0], X + 0.5 * dt * k1[1], I + 0.5 * dt * k1[2], Gs + 0.5 * dt * k1[3])
    k3 = rhs(G + 0.5 * dt * k2[0], X + 0.5 * dt * k2[1], I + 0.5 * dt * k2[2], Gs + 0.5 * dt * k2[3])
    k4 = rhs(G + dt * k3[0], X + dt * k3[1], I + dt * k3[2], Gs + dt * k3[3])
    return (
        G + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        X + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        I + (dt / 6.0) * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
        Gs + (dt / 6.0) * (k1[3] + 2.0 * k2[3] + 2.0 * k3[3] + k4[3]),
    )
