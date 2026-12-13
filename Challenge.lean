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

/-! ## 3. Ten Target Theorems (Palomar Audit Surface) -/

/-- **Theorem 1 (Positivity Invariance & Exact IOB Potential Conservation):** -/
theorem positivity_and_iob_conservation (p : GlyParams)
    (hp : p.Valid) {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hdist : DisturbancesValid p u D kappa r_ex a b)
    (hGa : 0 < G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a) :
    (∀ t ∈ Set.Icc a b, 0 < G t ∧ 0 ≤ X t ∧ 0 ≤ I t ∧ 0 ≤ p.iobPhi (X t) (I t)) ∧
    (∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => p.iobPhi (X s) (I s)) (-X t + (p.p3 / (p.p2 * p.n)) * u t) t) ∧
    ((∀ t ∈ Set.Ioo a b, u t = 0) →
      ∀ t ∈ Set.Icc a b, p.iobPhi (X t) (I t) ≤ p.iobPhi (X a) (I a)) := by
  sorry

/-- **Theorem 2 (Continuous-Time Twin IOB-HOCBF Safety Invariance & Zero Deadlock):** -/
theorem continuous_iob_hocbf_safety (p : GlyParams)
    (hp : p.Valid) (hfe : p.ExerciseFeasible)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hdist : DisturbancesValid p u D kappa r_ex a b)
    (hGa : 0 < G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a)
    (hB1a : 0 ≤ p.B1 (G a) (X a) (I a)) (hB2a : 0 ≤ p.B2 (X a) (I a))
    (hcap : ∀ t ∈ Set.Ioo a b, u t ≤ p.uCap lam2 (X t) (I t))
    (hnadir : ∀ t ∈ Set.Ioo a b, G t ≤ p.Geq → u t ≤ p.uNadir lam1 (G t) (X t) (I t)) :
    (∀ t ∈ Set.Icc a b,
      0 ≤ p.B2 (X t) (I t) ∧
      0 ≤ p.B1 (G t) (X t) (I t) ∧
      p.Gmin * Real.exp (p.Smax * p.iobPhi (X t) (I t)) ≤ G t ∧
      p.Gmin ≤ G t) ∧
    (∀ G0 X0 I0 : ℝ, 0 < G0 → 0 ≤ X0 → 0 ≤ p.B1 G0 X0 I0 → 0 ≤ p.B2 X0 I0 →
      0 ≤ p.uCap lam2 X0 I0 ∧ (G0 ≤ p.Geq → 0 ≤ p.uNadir lam1 G0 X0 I0)) := by
  sorry

/-- **Theorem 3 (Closed-Form CBF-QP Minimal-Intervention Optimality):** -/
theorem cbf_qp_minimal_override_optimality
    (u_nom u_max u_cbf : ℝ) (humax : 0 ≤ u_max) (hucbf : 0 ≤ u_cbf) :
    let u_star := GlyParams.cbfQpFilter u_nom u_max u_cbf
    (0 ≤ u_star ∧ u_star ≤ u_max ∧ u_star ≤ u_cbf) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ u_max → u ≤ u_cbf →
      (u_star - u_nom) ^ 2 ≤ (u - u_nom) ^ 2) ∧
    (0 ≤ u_nom → u_nom ≤ u_max → u_nom ≤ u_cbf → u_star = u_nom) := by
  sorry

/-- **Theorem 4 (Sampled-Data Pump Cycle & Unlimited CGM Dropout Safety Horizon):** -/
theorem sampled_data_and_dropout_horizon (p : GlyParams)
    (hp : p.Valid) (hfe : p.ExerciseFeasible)
    {u_k : ℝ} (huk : 0 ≤ u_k) {D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p (fun _ => u_k) D kappa r_ex G X I a b)
    (hdist : DisturbancesValid p (fun _ => u_k) D kappa r_ex a b)
    (hGa : 0 < G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a)
    (hB1a : 0 ≤ p.B1 (G a) (X a) (I a)) (hB2a : 0 ≤ p.B2 (X a) (I a))
    (hstep : p.pumpScale * u_k * (b - a) ≤ min (p.B1 (G a) (X a) (I a)) (p.B2 (X a) (I a))) :
    ∀ t ∈ Set.Icc a b,
      0 ≤ p.B2 (X t) (I t) ∧
      0 ≤ p.B1 (G t) (X t) (I t) ∧
      p.Gmin ≤ G t := by
  sorry

/-- **Theorem 5 (Interstitial CGM Sensor Diffusion Lag & Bounded Noise Tube):** -/
theorem cgm_interstitial_lag_and_noise_tube (p : GlyParams)
    (hp : p.Valid)
    {k_cgm M eps_cgm : ℝ} (hk : 0 < k_cgm) (hM : 0 ≤ M) (heps : 0 ≤ eps_cgm)
    {G G' Gs : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hGc : ContinuousOn G (Set.Icc a b))
    (hGd : ∀ t ∈ Set.Ioo a b, HasDerivAt G (G' t) t)
    (hM_ge : ∀ t ∈ Set.Ioo a b, -M ≤ G' t)
    (hcgm : IsCgmLagSol k_cgm G Gs a b) :
    let dLag := max (Gs a - G a) (M / k_cgm)
    (∀ t ∈ Set.Icc a b, Gs t - G t ≤ dLag) ∧
    (∀ t ∈ Set.Icc a b, ∀ G_hat X0 I0 : ℝ,
      |G_hat - Gs t| ≤ eps_cgm →
      0 < G_hat - eps_cgm - dLag →
      G_hat - eps_cgm - dLag ≤ G t ∧
      p.B1 (G_hat - eps_cgm - dLag) X0 I0 ≤ p.B1 (G t) X0 I0) := by
  sorry

/-- **Theorem 6 (Population Parametric Robustness Across Unknown Patient Box `Theta`):** -/
theorem population_parametric_robustness (pw p : GlyParams)
    (hpw : pw.Valid) (hfe_w : pw.ExerciseFeasible)
    (hp : p.Valid) (hbox : InPopulationBox pw p)
    {u_k : ℝ} (huk : 0 ≤ u_k) {D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p (fun _ => u_k) D kappa r_ex G X I a b)
    (hdist : DisturbancesValid p (fun _ => u_k) D kappa r_ex a b)
    (hGa : 0 < G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a)
    (hB1w : 0 ≤ pw.B1 (G a) (X a) (I a)) (hB2w : 0 ≤ pw.B2 (X a) (I a))
    (hstep_w : pw.pumpScale * u_k * (b - a) ≤ min (pw.B1 (G a) (X a) (I a)) (pw.B2 (X a) (I a))) :
    p.ExerciseFeasible ∧
    (∀ t ∈ Set.Icc a b,
      0 ≤ p.B2 (X t) (I t) ∧
      0 ≤ p.B1 (G t) (X t) (I t) ∧
      pw.Gmin ≤ G t) := by
  sorry

/-- **Theorem 7 (Impossibility of IOB-Blind Reactive Threshold-Suspend Control):** -/
theorem reactive_controller_hypoglycemia_impossibility (p : GlyParams)
    (hp : p.Valid) {kappa r_ex G X I : ℝ → ℝ}
    (T : ℝ) (hT : T = Real.log 4 / min p.p2 (p.n / 2))
    (hsol : IsBergmanSol p (fun _ => 0) (fun _ => 0) kappa r_ex G X I 0 T)
    (hkap : ∀ t ∈ Set.Ioo 0 T, 1 ≤ 1 + kappa t)
    (hrex : ∀ t ∈ Set.Ioo 0 T, 0 ≤ r_ex t)
    (hG0 : p.Gmin ≤ G 0) (hX0 : 0 ≤ X 0) (hI0 : 0 ≤ I 0)
    (hIOB_excess :
      Real.log (G 0 / p.Gmin) + p.p1 * (p.Gb / p.Gmin - 1) * T < (1 / 2) * p.iobPhi (X 0) (I 0)) :
    ∃ t ∈ Set.Icc 0 T, G t < p.Gmin := by
  sorry

/-- **Theorem 8 (Exact Critical Unannounced Exercise Threshold — Sufficiency & Necessity):** -/
theorem exercise_sensitivity_surge_critical_threshold (p : GlyParams) (hp : p.Valid) :
    (p.ExerciseFeasible ↔ p.rmax < p.p1 * (p.Gb / p.Gmin - 1)) ∧
    (∀ (r_const Gmax : ℝ), p.p1 * (p.Gb / p.Gmin - 1) < r_const → 0 < Gmax →
      ∃ T : ℝ, 0 < T ∧
        ∀ {u kappa G X I : ℝ → ℝ},
          IsBergmanSol p u (fun _ => 0) kappa (fun _ => r_const) G X I 0 T →
          (∀ t ∈ Set.Ioo 0 T, 0 ≤ u t ∧ 0 ≤ 1 + kappa t) →
          0 < G 0 → G 0 ≤ Gmax → 0 ≤ X 0 → 0 ≤ I 0 →
          G T < p.Gmin) := by
  sorry

/-- **Theorem 9 (Bi-Hormonal Glucagon / Rescue-Carb Exact Separation Theorem):** -/
theorem bihormonal_glucagon_rescue_separation (p : GlyParams)
    (hp : p.Valid) {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hu : ∀ t ∈ Set.Ioo a b, 0 ≤ u t)
    (hkap : ∀ t ∈ Set.Ioo a b, 0 ≤ 1 + kappa t)
    (hrex : ∀ t ∈ Set.Ioo a b, 0 ≤ r_ex t)
    (hGa : p.Gmin ≤ G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a)
    (hrescue : ∀ t ∈ Set.Ioo a b,
      ((1 + kappa t) * X t + r_ex t) * p.Gmin - p.p1 * (p.Gb - p.Gmin) ≤ D t) :
    ∀ t ∈ Set.Icc a b, p.Gmin ≤ G t := by
  sorry

/-- **Theorem 10 (Indefinite Multi-Cycle Closed-Loop AID Safety Under Irregular Sampling & CGM Bounds):** -/
theorem multi_cycle_sampled_aid_indefinite_safety (pw p : GlyParams)
    (hpw : pw.Valid) (hfe_w : pw.ExerciseFeasible)
    (hp : p.Valid) (hbox : InPopulationBox pw p)
    (τ u_seq G_lb : ℕ → ℝ) (D kappa r_ex G X I : ℝ → ℝ)
    (hτ : ∀ k, τ k < τ (k + 1))
    (hu : ∀ k, 0 ≤ u_seq k)
    (hsol : ∀ k, IsBergmanSol p (fun _ => u_seq k) D kappa r_ex G X I (τ k) (τ (k + 1)))
    (hdist : ∀ k, DisturbancesValid p (fun _ => u_seq k) D kappa r_ex (τ k) (τ (k + 1)))
    (hG0 : 0 < G (τ 0)) (hX0 : 0 ≤ X (τ 0)) (hI0 : 0 ≤ I (τ 0))
    (hB10 : 0 ≤ p.B1 (G (τ 0)) (X (τ 0)) (I (τ 0)))
    (hB20 : 0 ≤ p.B2 (X (τ 0)) (I (τ 0)))
    (hGlb : ∀ k, 0 < G_lb k ∧ G_lb k ≤ G (τ k))
    (hctrl : ∀ k,
      u_seq k = 0 ∨
      pw.pumpScale * u_seq k * (τ (k + 1) - τ k) ≤
        min (pw.B1 (G_lb k) (X (τ k)) (I (τ k))) (pw.B2 (X (τ k)) (I (τ k)))) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
      0 ≤ p.B2 (X t) (I t) ∧
      0 ≤ p.B1 (G t) (X t) (I t) ∧
      pw.Gmin ≤ G t := by
  sorry

end SafeGlycemia
