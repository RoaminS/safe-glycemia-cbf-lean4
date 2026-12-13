module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib

@[expose] public section
noncomputable section

namespace SafeGlycemia

/-! ## 1. Bergman 3-Compartment Glucose-Insulin PK/PD Parameters -/

/-- Physiological parameters for the 3-compartment Bergman glucose-insulin model
with endogenous recovery `p1`, remote insulin clearance `p2`, plasma-to-remote
gain `p3`, plasma insulin clearance `n`, basal glucose equilibrium `Gb`,
hypoglycemia safety floor `Gmin`, unannounced exercise sensitivity surge ceiling
`Smax >= 1`, and maximum non-insulin-mediated exercise glucose uptake `rmax >= 0`. -/
structure GlyParams where
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  n : ℝ
  Gb : ℝ
  Gmin : ℝ
  Smax : ℝ
  rmax : ℝ

namespace GlyParams

/-- Physiological positivity and exercise-equilibrium feasibility constraints. -/
def Valid (p : GlyParams) : Prop :=
  0 < p.p1 ∧ 0 < p.p2 ∧ 0 < p.p3 ∧ 0 < p.n ∧
  0 < p.Gmin ∧ p.Gmin < p.Gb ∧ 1 ≤ p.Smax ∧ 0 ≤ p.rmax

/-- Exercise-shifted basal equilibrium glucose `G_eq = p1 / (p1 + rmax) * Gb`. -/
def Geq (p : GlyParams) : ℝ := (p.p1 / (p.p1 + p.rmax)) * p.Gb

/-- Feasibility condition guaranteeing insulin-only suspension prevents hypoglycemia
under sustained worst-case non-insulin exercise uptake `rmax`. -/
def ExerciseFeasible (p : GlyParams) : Prop :=
  p.Gmin < p.Geq

/-- Exact dimensionless Insulin-on-Board (IOB) action potential:
`Phi(X, I) = X / p2 + (p3 / (p2 * n)) * I`, satisfying `dPhi/dt = -X + (p3 / (p2 * n)) * u`. -/
def iobPhi (p : GlyParams) (X I : ℝ) : ℝ :=
  X / p.p2 + (p.p3 / (p.p2 * p.n)) * I

/-- Effective pump-to-log-nadir sensitivity scale `Smax * p3 / (p2 * n)`. -/
def pumpScale (p : GlyParams) : ℝ :=
  p.Smax * (p.p3 / (p.p2 * p.n))

/-- Primary predictive log-nadir Control Barrier Function `B1(G, X, I)`. -/
def B1 (p : GlyParams) (G X I : ℝ) : ℝ :=
  Real.log (G / p.Gmin) - p.Smax * p.iobPhi X I

/-- Universal hyperglycemia & exercise-safe IOB ceiling barrier `B2(X, I)`. -/
def B2 (p : GlyParams) (X I : ℝ) : ℝ :=
  Real.log (p.Geq / p.Gmin) - p.Smax * p.iobPhi X I

/-- Continuous-time IOB-Cap CBF upper ceiling on insulin infusion `u(t)`. -/
def uCap (p : GlyParams) (lam2 X I : ℝ) : ℝ :=
  (p.p2 * p.n / p.p3) * (X + (lam2 / p.Smax) * p.B2 X I)

/-- Continuous-time predictive Nadir CBF upper ceiling on insulin infusion `u(t)`. -/
def uNadir (p : GlyParams) (lam1 G X I : ℝ) : ℝ :=
  (p.p2 * p.n / (p.Smax * p.p3)) * (p.p1 * (p.Gb / G - 1) - p.rmax + lam1 * p.B1 G X I)

/-- Closed-form unilateral CBF-QP safety filter clipping nominal command `u_nom`
to `[0, min u_max u_cbf]` when `0 <= u_cbf`. -/
def cbfQpFilter (u_nom u_max u_cbf : ℝ) : ℝ :=
  max 0 (min u_nom (min u_max u_cbf))

/-- Exact discrete-time sampled-data pump rate ceiling over a cycle of length `dt > 0`. -/
def uDiscreteCap (p : GlyParams) (dt G X I : ℝ) : ℝ :=
  min (p.B1 G X I) (p.B2 X I) / (p.pumpScale * dt)

/-- Right-hand side of plasma glucose dynamics `dG/dt`. -/
def dGdt (p : GlyParams) (kappa r_ex D G X : ℝ) : ℝ :=
  p.p1 * (p.Gb - G) - ((1 + kappa) * X + r_ex) * G + D

/-- Right-hand side of remote interstitial insulin action dynamics `dX/dt`. -/
def dXdt (p : GlyParams) (X I : ℝ) : ℝ :=
  -p.p2 * X + p.p3 * I

/-- Right-hand side of active plasma insulin dynamics `dI/dt`. -/
def dIdt (p : GlyParams) (u I : ℝ) : ℝ :=
  -p.n * I + u

end GlyParams

/-! ## 2. Continuous-Time 3-ODE & 4-ODE CGM Solutions -/

/-- A continuous-time Bergman 3-compartment trajectory `(G, X, I)` on `[a, b]` driven by
unilateral insulin infusion `u`, meal carbohydrate appearance `D`, and time-varying
exercise disturbances `(kappa, r_ex)`. -/
def IsBergmanSol (p : GlyParams) (u D kappa r_ex G X I : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn G (Set.Icc a b) ∧
  ContinuousOn X (Set.Icc a b) ∧
  ContinuousOn I (Set.Icc a b) ∧
  (∀ t ∈ Set.Ioo a b,
    HasDerivAt G (p.dGdt (kappa t) (r_ex t) (D t) (G t) (X t)) t ∧
    HasDerivAt X (p.dXdt (X t) (I t)) t ∧
    HasDerivAt I (p.dIdt (u t) (I t)) t)

/-- Admissible physiological disturbances on `[a, b]`: unilateral pump `u >= 0`,
nonnegative meals `D >= 0`, bounded exercise sensitivity `0 <= 1 + kappa <= Smax`,
and bounded non-insulin exercise uptake `0 <= r_ex <= rmax`. -/
def DisturbancesValid (p : GlyParams) (u D kappa r_ex : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo a b,
    0 ≤ u t ∧ 0 ≤ D t ∧
    0 ≤ 1 + kappa t ∧ 1 + kappa t ≤ p.Smax ∧
    0 ≤ r_ex t ∧ r_ex t ≤ p.rmax

/-- First-order interstitial CGM sensor lag dynamics `dGs/dt = k_cgm * (G - Gs)` on `[a, b]`. -/
def IsCgmLagSol (k_cgm : ℝ) (G Gs : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn Gs (Set.Icc a b) ∧
  (∀ t ∈ Set.Ioo a b, HasDerivAt Gs (k_cgm * (G t - Gs t)) t)

/-- Population parametric uncertainty box `Theta`: true patient parameters `p` are
dominated by worst-case population bounds `pw` (lower bounds on `p1, p2, n, Gb`,
upper bound on `p3`, shared floor `Gmin` and exercise bounds `Smax, rmax`). -/
def InPopulationBox (pw p : GlyParams) : Prop :=
  pw.p1 ≤ p.p1 ∧ pw.p2 ≤ p.p2 ∧ p.p3 ≤ pw.p3 ∧ pw.n ≤ p.n ∧
  pw.Gb ≤ p.Gb ∧ p.Gmin = pw.Gmin ∧ p.Smax = pw.Smax ∧ p.rmax = pw.rmax

end SafeGlycemia
