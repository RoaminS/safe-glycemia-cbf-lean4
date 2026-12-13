module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import SafeGlycemia.Core

@[expose] public section
noncomputable section

namespace SafeGlycemia

/-! ## Section 1: Proof of Theorem 7 (Impossibility of IOB-Blind Reactive Suspend Control) -/

/-- **Theorem 7 (Impossibility of IOB-Blind Reactive Threshold-Suspend Control):**
Even under instantaneous total pump shutoff `u(t) = 0`, any Bergman 3-ODE trajectory
starting at `G(0) >= Gmin` with excess insulin-on-board `Phi(X(0), I(0))` above the
explicit Lyapunov threshold MUST drop strictly below `Gmin` before `T = log 4 / min(p2, n/2)`. -/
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
  have _ := hG0
  rcases hp with ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hp_valid : p.Valid := ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  let μ : ℝ := min p.p2 (p.n / 2)
  have hμ_pos : 0 < μ := lt_min hp2 (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hT_pos : 0 < T := by rw [hT]; exact div_pos hlog4_pos hμ_pos
  have hT_nn : 0 ≤ T := le_of_lt hT_pos
  have hxi := xi_nonneg_of_sol hp_valid hT_nn hsol (fun _ _ => le_rfl) hX0 hI0
  -- Lyapunov decay of V(X, I) = X / p2 + (2 * p3 / (p2 * n)) * I when u = 0
  let V : ℝ → ℝ := fun s => X s / p.p2 + (2 * p.p3 / (p.p2 * p.n)) * I s
  have hVc : ContinuousOn V (Set.Icc 0 T) :=
    (hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)
  have hVd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V (-X t - (p.p3 / p.p2) * I t) t := by
    intro t ht
    have h1 := (hsol.2.2.2 t ht).2.1.div_const p.p2
    have h2 := (hsol.2.2.2 t ht).2.2.const_mul (2 * p.p3 / (p.p2 * p.n))
    have hsum : HasDerivAt V (p.dXdt (X t) (I t) / p.p2 + (2 * p.p3 / (p.p2 * p.n)) * p.dIdt 0 (I t)) t :=
      h1.add h2
    have heq : p.dXdt (X t) (I t) / p.p2 + (2 * p.p3 / (p.p2 * p.n)) * p.dIdt 0 (I t) =
        -X t - (p.p3 / p.p2) * I t := by
      dsimp only [GlyParams.dXdt, GlyParams.dIdt]
      field_simp [ne_of_gt hp2, ne_of_gt hn]
      ring
    rwa [heq] at hsum
  have hV_up := exp_upper_of_deriv_le (f := V) (f' := fun t => -X t - (p.p3 / p.p2) * I t)
    (M := -μ) hT_nn hVc hVd fun t ht => by
      have ht_icc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hXt := (hxi t ht_icc).1
      have hIt := (hxi t ht_icc).2
      have hμ1 : μ ≤ p.p2 := min_le_left _ _
      have hμ2 : μ ≤ p.n / 2 := min_le_right _ _
      have hterm1 : μ * (X t / p.p2) ≤ X t := by
        have h1 := mul_le_mul_of_nonneg_right hμ1 (div_nonneg hXt (le_of_lt hp2))
        rwa [mul_div_cancel₀ _ (ne_of_gt hp2)] at h1
      have hterm2 : μ * ((2 * p.p3 / (p.p2 * p.n)) * I t) ≤ (p.p3 / p.p2) * I t := by
        have hpos_c : 0 ≤ (2 * p.p3 / (p.p2 * p.n)) * I t :=
          mul_nonneg (div_nonneg (by linarith) (le_of_lt (mul_pos hp2 hn))) hIt
        have h1 := mul_le_mul_of_nonneg_right hμ2 hpos_c
        have heq : p.n / 2 * (2 * p.p3 / (p.p2 * p.n) * I t) = (p.p3 / p.p2) * I t := by
          field_simp [ne_of_gt hp2, ne_of_gt hn]
        linarith
      dsimp only [V]
      linarith
  have hVT : p.iobPhi (X T) (I T) ≤ (1 / 2) * p.iobPhi (X 0) (I 0) := by
    have h1 := hV_up T ⟨hT_nn, le_rfl⟩
    rw [sub_zero] at h1
    have hexp_eq : Real.exp (-μ * T) = 1 / 4 := by
      have harg : -μ * T = -Real.log 4 := by
        rw [hT]; dsimp only [μ]; field_simp [ne_of_gt hμ_pos]
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [hexp_eq] at h1
    have hphi_le_V : p.iobPhi (X T) (I T) ≤ V T := by
      dsimp only [GlyParams.iobPhi, V]
      have hIT := (hxi T ⟨hT_nn, le_rfl⟩).2
      have hcoeff : 0 ≤ (p.p3 / (p.p2 * p.n)) * I T := mul_nonneg (by positivity) hIT
      have heq : 2 * p.p3 / (p.p2 * p.n) * I T = 2 * ((p.p3 / (p.p2 * p.n)) * I T) := by ring
      linarith
    have hV0_le : V 0 ≤ 2 * p.iobPhi (X 0) (I 0) := by
      dsimp only [GlyParams.iobPhi, V]
      have hX0_div : 0 ≤ X 0 / p.p2 := div_nonneg hX0 (le_of_lt hp2)
      have heq : 2 * p.p3 / (p.p2 * p.n) * I 0 = 2 * ((p.p3 / (p.p2 * p.n)) * I 0) := by ring
      linarith
    linarith
  -- Proof by contradiction: suppose G(t) >= Gmin on ALL of [0, T]
  by_contra hsafe
  push Not at hsafe
  have hGpos : ∀ t ∈ Set.Icc 0 T, 0 < G t := fun t ht => lt_of_lt_of_le hGmin (hsafe t ht)
  let c_drift : ℝ := p.p1 * (p.Gb / p.Gmin - 1)
  let W : ℝ → ℝ := fun s => Real.log (G s / p.Gmin) - p.iobPhi (X s) (I s) - c_drift * s
  have hWc : ContinuousOn W (Set.Icc 0 T) :=
    ((continuousOn_log_div_const hGmin hsol.1 hGpos).sub
      ((hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1))).sub
      (continuousOn_const.mul continuousOn_id)
  have hWd : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt W (p.p1 * (p.Gb / G t - 1) - kappa t * X t - r_ex t - c_drift) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hGt := hGpos t ht_icc
    have h1 := hasDerivAt_log_div_const hGmin hGt (hsol.2.2.2 t ht).1
    have h2 := hasDerivAt_iobPhi hp_valid hsol ht
    have h3 : HasDerivAt (fun s => c_drift * s) c_drift t := by
      simpa using (hasDerivAt_id t).const_mul c_drift
    have hsub : HasDerivAt W
        ((p.dGdt (kappa t) (r_ex t) 0 (G t) (X t) / G t - (-X t + (p.p3 / (p.p2 * p.n)) * 0)) - c_drift) t :=
      (h1.sub h2).sub h3
    have heq : (p.dGdt (kappa t) (r_ex t) 0 (G t) (X t) / G t - (-X t + (p.p3 / (p.p2 * p.n)) * 0)) - c_drift =
        p.p1 * (p.Gb / G t - 1) - kappa t * X t - r_ex t - c_drift := by
      dsimp only [GlyParams.dGdt]
      field_simp [ne_of_gt hGt]
      ring
    rwa [heq] at hsub
  have hW_anti : AntitoneOn W (Set.Icc 0 T) :=
    anti_on_Icc_of_deriv_nonpos hWc hWd fun t ht => by
      have ht_icc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hGt_ge : p.Gmin ≤ G t := hsafe t ht_icc
      have hXt_nn : 0 ≤ X t := (hxi t ht_icc).1
      have hGb_div : p.Gb / G t ≤ p.Gb / p.Gmin :=
        div_le_div_of_nonneg_left (le_of_lt (lt_trans hGmin hGb)) hGmin hGt_ge
      have hkap_nn : 0 ≤ kappa t := by linarith [hkap t ht]
      have hrex_t : 0 ≤ r_ex t := hrex t ht
      dsimp only [c_drift]
      nlinarith
  have hWT_le : W T ≤ W 0 := hW_anti ⟨le_rfl, hT_nn⟩ ⟨hT_nn, le_rfl⟩ hT_nn
  dsimp only [W, c_drift] at hWT_le
  rw [mul_zero, sub_zero] at hWT_le
  have hGT_ge : p.Gmin ≤ G T := hsafe T ⟨hT_nn, le_rfl⟩
  have hlogT_nn : 0 ≤ Real.log (G T / p.Gmin) :=
    Real.log_nonneg ((one_le_div hGmin).mpr hGT_ge)
  linarith

/-! ## Section 2: Proof of Theorem 8 (Exact Critical Exercise Threshold) -/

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
  rcases hp with ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hp_valid : p.Valid := ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  refine ⟨?_, ?_⟩
  · -- Exact equivalence: Gmin < Geq ↔ rmax < p1 * (Gb / Gmin - 1)
    dsimp only [GlyParams.ExerciseFeasible, GlyParams.Geq]
    have hden : 0 < p.p1 + p.rmax := by linarith
    constructor
    · intro hlt
      have h1 : p.Gmin * (p.p1 + p.rmax) < p.p1 * p.Gb := by
        have h2 : p.Gmin < p.p1 * p.Gb / (p.p1 + p.rmax) := by
          linarith [show (p.p1 / (p.p1 + p.rmax)) * p.Gb = p.p1 * p.Gb / (p.p1 + p.rmax) by ring]
        exact (lt_div_iff₀ hden).mp h2
      have h3 : p.rmax * p.Gmin < p.p1 * (p.Gb - p.Gmin) := by linarith
      have h4 := (lt_div_iff₀ hGmin).mpr h3
      have heq : p.p1 * (p.Gb - p.Gmin) / p.Gmin = p.p1 * (p.Gb / p.Gmin - 1) := by
        field_simp [ne_of_gt hGmin]
      linarith
    · intro hlt
      have h1 : p.rmax * p.Gmin < p.p1 * (p.Gb - p.Gmin) := by
        have heq : p.p1 * (p.Gb / p.Gmin - 1) * p.Gmin = p.p1 * (p.Gb - p.Gmin) := by
          field_simp [ne_of_gt hGmin]
        nlinarith
      have h2 : p.Gmin * (p.p1 + p.rmax) < p.p1 * p.Gb := by linarith
      have h3 := (lt_div_iff₀ hden).mpr h2
      have heq : (p.p1 / (p.p1 + p.rmax)) * p.Gb = p.p1 * p.Gb / (p.p1 + p.rmax) := by ring
      linarith
  · -- Necessity: sustained r_const > p1*(Gb/Gmin - 1) forces G(T) < Gmin for ALL insulin trajectories
    intro r_const Gmax hr_gt hGmax_pos
    have _ := hGmax_pos
    have hr_pos : 0 < r_const := by
      have hratio : 0 < p.Gb / p.Gmin - 1 := by
        have : 1 < p.Gb / p.Gmin := (one_lt_div hGmin).mpr hGb
        linarith
      linarith [mul_pos hp1 hratio]
    have hrate_pos : 0 < p.p1 + r_const := by linarith
    let Geq_ex : ℝ := (p.p1 / (p.p1 + r_const)) * p.Gb
    have hGeq_lt : Geq_ex < p.Gmin := by
      dsimp only [Geq_ex]
      have h1 : p.p1 * (p.Gb - p.Gmin) < r_const * p.Gmin := by
        have heq : p.p1 * (p.Gb / p.Gmin - 1) * p.Gmin = p.p1 * (p.Gb - p.Gmin) := by
          field_simp [ne_of_gt hGmin]
        nlinarith
      have h2 : p.p1 * p.Gb < p.Gmin * (p.p1 + r_const) := by linarith
      have h3 := (div_lt_iff₀ hrate_pos).mpr h2
      have heq : (p.p1 / (p.p1 + r_const)) * p.Gb = p.p1 * p.Gb / (p.p1 + r_const) := by ring
      linarith
    have hgap_pos : 0 < p.Gmin - Geq_ex := by linarith
    let A : ℝ := max (p.Gmin - Geq_ex) (Gmax - Geq_ex)
    have hA_ge_gap : p.Gmin - Geq_ex ≤ A := le_max_left _ _
    have hA_pos : 0 < A := lt_of_lt_of_le hgap_pos hA_ge_gap
    have hratio_ge2 : (2 : ℝ) ≤ 2 * A / (p.Gmin - Geq_ex) := by
      rw [le_div_iff₀ hgap_pos]; linarith
    have hratio_gt1 : (1 : ℝ) < 2 * A / (p.Gmin - Geq_ex) := by linarith
    let T : ℝ := Real.log (2 * A / (p.Gmin - Geq_ex)) / (p.p1 + r_const)
    have hT_pos : 0 < T := div_pos (Real.log_pos hratio_gt1) hrate_pos
    refine ⟨T, hT_pos, ?_⟩
    intro u kappa G X I hsol huk hG0 hG0_le hX0 hI0
    have hT_nn : 0 ≤ T := le_of_lt hT_pos
    have hxi := xi_nonneg_of_sol hp_valid hT_nn hsol (fun t ht => (huk t ht).1) hX0 hI0
    have hG_ico := g_pos_ico_of_sol hp_valid hsol (fun _ _ => le_rfl) hG0
    let f : ℝ → ℝ := fun s => G s - Geq_ex
    have hfc : ContinuousOn f (Set.Icc 0 T) := hsol.1.sub continuousOn_const
    have hfd : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt f (p.dGdt (kappa t) r_const 0 (G t) (X t)) t := fun t ht =>
      (hsol.2.2.2 t ht).1.sub_const Geq_ex
    have hf_up := exp_upper_of_deriv_le (f := f) (f' := fun t => p.dGdt (kappa t) r_const 0 (G t) (X t))
      (M := -(p.p1 + r_const)) hT_nn hfc hfd fun t ht => by
        have hGt_pos : 0 < G t := hG_ico t ⟨le_of_lt ht.1, ht.2⟩
        have hXt_nn : 0 ≤ X t := (hxi t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).1
        have hkap_nn : 0 ≤ 1 + kappa t := (huk t ht).2
        have hins_nn : 0 ≤ (1 + kappa t) * X t * G t :=
          mul_nonneg (mul_nonneg hkap_nn hXt_nn) (le_of_lt hGt_pos)
        have hident : p.p1 * (p.Gb - G t) - r_const * G t = -(p.p1 + r_const) * (G t - Geq_ex) := by
          dsimp only [Geq_ex]
          field_simp [ne_of_gt hrate_pos]
          ring
        dsimp only [GlyParams.dGdt, f]
        linarith
    have hend := hf_up T ⟨hT_nn, le_rfl⟩
    rw [sub_zero] at hend
    have hexp_eq : Real.exp (-(p.p1 + r_const) * T) = (p.Gmin - Geq_ex) / (2 * A) := by
      have harg : -(p.p1 + r_const) * T = -Real.log (2 * A / (p.Gmin - Geq_ex)) := by
        dsimp only [T]; field_simp [ne_of_gt hrate_pos]
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [ne_of_gt hgap_pos, ne_of_gt hA_pos]
    rw [hexp_eq] at hend
    have hf0_le : f 0 ≤ A := by
      dsimp only [f]
      exact le_trans (by linarith) (le_max_right (p.Gmin - Geq_ex) (Gmax - Geq_ex))
    have hmul : f 0 * ((p.Gmin - Geq_ex) / (2 * A)) ≤ A * ((p.Gmin - Geq_ex) / (2 * A)) :=
      mul_le_mul_of_nonneg_right hf0_le (by positivity)
    have hsimp : A * ((p.Gmin - Geq_ex) / (2 * A)) = (p.Gmin - Geq_ex) / 2 := by
      field_simp [ne_of_gt hA_pos]
    dsimp only [f] at hend
    linarith

/-! ## Section 3: Proof of Theorem 9 (Bi-Hormonal Glucagon Rescue Separation) -/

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
  have hxi := xi_nonneg_of_sol hp hab hsol hu hXa hIa
  have hfc : ContinuousOn (fun s => G s - p.Gmin) (Set.Icc a b) := hsol.1.sub continuousOn_const
  have hfd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => G s - p.Gmin)
      (p.dGdt (kappa t) (r_ex t) (D t) (G t) (X t)) t := fun t ht =>
    (hsol.2.2.2 t ht).1.sub_const p.Gmin
  have hnn := nonneg_of_exp_deriv_nonneg_on_neg (lam := 0) hab hfc hfd (by linarith) fun t ht hneg => by
    have ht_icc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hXt_nn : 0 ≤ X t := (hxi t ht_icc).1
    have hcoeff_nn : 0 ≤ p.p1 + ((1 + kappa t) * X t + r_ex t) := by
      have hp1 := hp.1
      have hprod : 0 ≤ (1 + kappa t) * X t := mul_nonneg (hkap t ht) hXt_nn
      linarith [hrex t ht]
    have hres_t := hrescue t ht
    rw [zero_mul, add_zero]
    dsimp only [GlyParams.dGdt]
    -- p1*(Gb - G) - ((1+kap)*X + r_ex)*G + D
    -- = (p1*(Gb - Gmin) - ((1+kap)*X + r_ex)*Gmin + D) + (p1 + (1+kap)*X + r_ex)*(Gmin - G)
    have hident : p.p1 * (p.Gb - G t) - ((1 + kappa t) * X t + r_ex t) * G t + D t =
        (p.p1 * (p.Gb - p.Gmin) - ((1 + kappa t) * X t + r_ex t) * p.Gmin + D t) +
          (p.p1 + ((1 + kappa t) * X t + r_ex t)) * (p.Gmin - G t) := by ring
    rw [hident]
    nlinarith
  intro t ht
  linarith [hnn t ht]

end SafeGlycemia
