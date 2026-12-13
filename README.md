# SafeGlycemia-CBF: Closed-Form IOB-Compensated Control Barrier Functions for Automated Insulin Delivery Under CGM Lag, Exercise Surges, and Sensor Dropouts (Lean 4)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **10 comparator-checked theorems** establishing exact continuous-time and sampled-data hypoglycemia prevention for unilateral automated insulin delivery (artificial pancreas) modeled by the 3-compartment Bergman glucose–insulin PK/PD minimal model coupled with first-order interstitial continuous glucose monitor (CGM) diffusion lag.

## Main Formalized Results (10 Comparator Declarations)

1. **Positivity Invariance & Exact IOB Potential Conservation (`SafeGlycemia.positivity_and_iob_conservation`)**:
   Certifies $G(t) > 0, X(t) \ge 0, I(t) \ge 0$ and introduces the dimensionless Insulin-on-Board (IOB) action potential $\Phi(X, I) = X/p_2 + (p_3/(p_2 n)) I$, whose time derivative cancels plasma–interstitial coupling identically: $\dot{\Phi} = -X + (p_3/(p_2 n)) u$, guaranteeing monotone IOB decay under pump suspension.
2. **Continuous-Time Twin IOB-HOCBF Safety Invariance & Zero Deadlock (`SafeGlycemia.continuous_iob_hocbf_safety`)**:
   Constructs twin closed-form log-nadir Control Barrier Functions $(B_1, B_2)$ using the exercise-shifted equilibrium $G_{\mathrm{eq}} = \frac{p_1}{p_1 + r_{\max}} G_b$, proving forward invariance $G(t) \ge G_{\min}\exp(S_{\max}\Phi(X, I)) \ge G_{\min}$ under unilateral pump $u \ge 0$, arbitrary nonnegative meals $D \ge 0$, and time-varying unannounced exercise surges, while guaranteeing $u = 0$ is always feasible (zero deadlock).
3. **Closed-Form CBF-QP Minimal-Intervention Optimality (`SafeGlycemia.cbf_qp_minimal_override_optimality`)**:
   Proves that $u^* = \max(0, \min(u_{\mathrm{nom}}, \min(u_{\max}, u_{\mathrm{CBF}})))$ is the unique global $L^2$ minimizer over safe unilateral pump commands and preserves $u^* = u_{\mathrm{nom}}$ whenever the nominal controller is already safe.
4. **Sampled-Data Pump Cycle & Unlimited CGM Dropout Safety Horizon (`SafeGlycemia.sampled_data_and_dropout_horizon`)**:
   Certifies the exact discrete-time zero-order-hold pump ceiling $c_{\mathrm{pump}} u_k (b - a) \le \min(B_1(a), B_2(a))$ across arbitrary cycle intervals $[a, b]$ without conservative Lipschitz remainders, immediately guaranteeing an **unlimited certified safety horizon** under automatic pump suspension ($u_k = 0$) during prolonged CGM sensor blackouts.
5. **Interstitial CGM Diffusion Lag & Bounded Sensor Noise Tube (`SafeGlycemia.cgm_interstitial_lag_and_noise_tube`)**:
   For $\dot{G}_s = k_{\mathrm{cgm}}(G - G_s)$ under bounded plasma descent $\dot{G} \ge -M$ and measurement noise $|\hat{G}_s - G_s| \le \varepsilon_{\mathrm{cgm}}$, proves the exact lag envelope $G_s(t) - G(t) \le \Delta_{\mathrm{lag}} = \max(G_s(a) - G(a), M / k_{\mathrm{cgm}})$ and shows that $G_{\mathrm{lb}} = \hat{G}_s - \varepsilon_{\mathrm{cgm}} - \Delta_{\mathrm{lag}} \le G(t)$ yields a conservative lower bound on $B_1$.
6. **Population Parametric Robustness Across Unknown Patient Box $\Theta$ (`SafeGlycemia.population_parametric_robustness`)**:
   Proves that a single worst-case barrier design (`InPopulationBox pw p`) simultaneously certifies $G(t) \ge G_{\min}$ across every unknown patient in $\Theta$ without individual parameter identification.
7. **Universal Impossibility of IOB-Blind Reactive Threshold-Suspend (`SafeGlycemia.reactive_controller_hypoglycemia_impossibility`)**:
   Using a universal Lyapunov functional $V(X, I) = X/p_2 + (2p_3/(p_2 n)) I$, proves for every valid parameter tuple that once initial IOB exceeds an explicit closed-form threshold, **even instantaneous total pump shutoff ($u \equiv 0$)** from euglycemia inevitably drops plasma glucose strictly below $G_{\min}$ within $T = \ln(4)/\min(p_2, n/2)$.
8. **Sharp Critical Unannounced Exercise Threshold (`SafeGlycemia.exercise_sensitivity_surge_critical_threshold`)**:
   Proves necessity and sufficiency of $r_{\max} < p_1(G_b / G_{\min} - 1)$: below the threshold insulin-only control is safe indefinitely; above it, every trajectory with $D \equiv 0$ crosses strictly below $G_{\min}$ in uniform finite time even at zero insulin.
9. **Bi-Hormonal Glucagon / Rescue-Carb Exact Separation (`SafeGlycemia.bihormonal_glucagon_rescue_separation`)**:
   Certifies the exact minimal exogenous rescue rate $D_{\mathrm{rescue}} \ge ((1+\kappa)X + r_{\mathrm{ex}})G_{\min} - p_1(G_b - G_{\min})$ restoring $G(t) \ge G_{\min}$ even from states strictly outside the insulin-only safe set.
10. **Indefinite Multi-Cycle Closed-Loop AID Safety (`SafeGlycemia.multi_cycle_sampled_aid_indefinite_safety`)**:
    Proves by induction across arbitrarily many irregular pump/CGM cycles $[\tau_k, \tau_{k+1}]$ that the population-wide CGM-compensated safety filter keeps $G(t) \ge G_{\min}$ indefinitely.

## Scope and Honesty Notes

- **10 comparator declarations** (`comparator.json`): `positivity_and_iob_conservation`, `continuous_iob_hocbf_safety`, `cbf_qp_minimal_override_optimality`, `sampled_data_and_dropout_horizon`, `cgm_interstitial_lag_and_noise_tube`, `population_parametric_robustness`, `reactive_controller_hypoglycemia_impossibility`, `exercise_sensitivity_surge_critical_threshold`, `bihormonal_glucagon_rescue_separation`, `multi_cycle_sampled_aid_indefinite_safety`.
- **Mathematical ODE scope & clinical disclaimer**: All Lean theorems establish exact properties of the 3-compartment Bergman PK/PD ODE and first-order interstitial CGM lag ODE. Companion Python benchmarks (`deliverable/benchmark_t1d_cohort.py`, 1,000 synthetic virtual T1D patients) are purely *in silico* ODE simulations distinct from the Lean theorems. **No human clinical validation, medical device certification, or clinical dosing recommendation is claimed.**
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences, zero compiler warnings, and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `SafeGlycemia.lean`, `SafeGlycemia/Defs.lean`, `SafeGlycemia/Core.lean`, `SafeGlycemia/DelayRobust.lean`, `SafeGlycemia/Separation.lean`). `Challenge.lean` intentionally contains **10 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (10 declarations)
lake comparator --config comparator.json

# 3. Run standalone Python exact tests (14 adversarial mutations) and 1,000-patient in-silico cohort
python3 -B deliverable/test_safe_glycemia.py
python3 -B deliverable/benchmark_t1d_cohort.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Standalone Python safety filter, test suite (14 mutations), and 1,000-patient virtual cohort benchmark in [`deliverable/`](deliverable/)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
