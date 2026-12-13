"""Reproducible 1,000-patient synthetic virtual T1D cohort benchmark for #18D SafeGlycemia-CBF.

Compares on identical 12-hour closed-loop scenarios (2 unannounced meals, 60-min unannounced
exercise surge, 10-min interstitial CGM lag, +-4 mg/dL CGM noise, 25-min CGM sensor dropout):
  1. Naive Reactive PD + Threshold-Suspend (80 mg/dL), holding rate during blackout
  2. SafeGlycemia-CBF (Population-Wide Worst-Case Box Theta — zero individual calibration, Theorem 6)
  3. SafeGlycemia-CBF (Personalized Patient Parameters, Theorems 4 & 5)

Purely synthetic in-silico ODE benchmark; no human clinical validation is claimed.
"""
import json
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from safe_glycemia import GlyParams, cbf_qp_filter, cgm_conservative_glucose_lb, rk4_step_bergman_cgm


def run_benchmark(n_patients: int = 1000, seed: int = 20261213) -> dict:
    rng = random.Random(seed)
    pw = GlyParams(
        p1=0.014, p2=0.020, p3=3.0e-5, n=0.075,
        Gb=100.0, Gmin=70.0, Smax=1.5, rmax=0.0025,
    )
    umax = 35.0
    k_cgm = 0.10
    eps_cgm = 4.0
    M_drop = 1.2
    cycle_min = 5.0
    dt_sim = 0.25
    horizon = 720.0
    total_steps = int(horizon / dt_sim)
    steps_per_cycle = int(cycle_min / dt_sim)

    def meal_rate(t: float, meals) -> float:
        s = 0.0
        for (t0, pk, tau) in meals:
            if t > t0:
                d = t - t0
                s += pk * (d / tau) * math.exp(1.0 - d / tau)
        return s

    def sim(mode: str, p: GlyParams, meals, ex_win, drop_win, phase: float):
        G, X, I, Gs = 115.0, 0.0, 0.0, 115.0
        u_cmd = 0.0
        min_G = G
        tir = 0
        hypo_steps = 0
        sev_hypo_steps = 0
        prev_Ghat = Gs
        design_p = pw if mode == "cbf_population" else p

        for step in range(total_steps):
            t = step * dt_sim
            in_ex = ex_win[0] <= t <= ex_win[1]
            kappa = 0.45 if in_ex else 0.0
            r_ex = 0.0022 if in_ex else 0.0
            D = meal_rate(t, meals)

            if step % steps_per_cycle == 0:
                in_drop = drop_win[0] <= t <= drop_win[1]
                G_hat = Gs + eps_cgm * math.sin(0.09 * t + phase)
                dG_est = (G_hat - prev_Ghat) / cycle_min
                prev_Ghat = G_hat
                if in_drop:
                    if mode != "naive_pid_suspend":
                        u_cmd = 0.0
                else:
                    u_nom = max(0.0, min(umax, 0.35 * (G_hat - 105.0) + 1.5 * max(0.0, dG_est)))
                    if mode == "naive_pid_suspend":
                        u_cmd = 0.0 if G_hat <= 80.0 else u_nom
                    else:
                        G_lb = cgm_conservative_glucose_lb(G_hat, eps_cgm, k_cgm, M_drop, 0.0)
                        if G_lb <= design_p.Gmin:
                            u_cmd = 0.0
                        else:
                            u_cbf = design_p.u_discrete_cap(cycle_min, G_lb, X, I)
                            u_cmd = cbf_qp_filter(u_nom, umax, u_cbf)

            G, X, I, Gs = rk4_step_bergman_cgm(p, G, X, I, Gs, u_cmd, D, kappa, r_ex, k_cgm, dt_sim)
            min_G = min(min_G, G)
            if 70.0 <= G <= 180.0:
                tir += 1
            if G < 70.0:
                hypo_steps += 1
            if G < 54.0:
                sev_hypo_steps += 1
        return min_G, 100.0 * tir / total_steps, hypo_steps > 0, sev_hypo_steps > 0

    modes = ["naive_pid_suspend", "cbf_population", "cbf_personalized"]
    agg = {m: {"hypo": 0, "sev": 0, "worst_min_G": 1e9, "tir_sum": 0.0} for m in modes}

    for _ in range(n_patients):
        p = GlyParams(
            p1=rng.uniform(0.014, 0.028),
            p2=rng.uniform(0.020, 0.035),
            p3=rng.uniform(1.5e-5, 3.0e-5),
            n=rng.uniform(0.075, 0.120),
            Gb=rng.uniform(100.0, 115.0),
            Gmin=70.0,
            Smax=1.5,
            rmax=0.0025,
        )
        meals = [
            (rng.uniform(20, 60), rng.uniform(3.5, 6.0), rng.uniform(25, 45)),
            (rng.uniform(300, 360), rng.uniform(3.0, 5.5), rng.uniform(30, 50)),
        ]
        ex0 = rng.uniform(110, 190)
        ex_win = (ex0, ex0 + 60.0)
        dr0 = rng.uniform(380, 440)
        drop_win = (dr0, dr0 + 25.0)
        phase = rng.uniform(0.0, 2.0 * math.pi)
        for m in modes:
            mg, tir, h, sh = sim(m, p, meals, ex_win, drop_win, phase)
            agg[m]["hypo"] += int(h)
            agg[m]["sev"] += int(sh)
            agg[m]["worst_min_G"] = min(agg[m]["worst_min_G"], mg)
            agg[m]["tir_sum"] += tir

    summary = {
        "seed": seed,
        "n_patients": n_patients,
        "horizon_min": horizon,
        "floor_Gmin_mg_dL": 70.0,
        "severe_floor_mg_dL": 54.0,
        "controllers": {},
    }
    for m in modes:
        d = agg[m]
        summary["controllers"][m] = {
            "hypo_lt70_patients": d["hypo"],
            "hypo_lt70_pct": round(100.0 * d["hypo"] / n_patients, 2),
            "severe_lt54_patients": d["sev"],
            "severe_lt54_pct": round(100.0 * d["sev"] / n_patients, 2),
            "worst_min_G_mg_dL": round(d["worst_min_G"], 2),
            "mean_TIR_70_180_pct": round(d["tir_sum"] / n_patients, 2),
        }
    return summary


if __name__ == "__main__":
    res = run_benchmark()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "benchmark_summary.json")
    with open(out_path, "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))
