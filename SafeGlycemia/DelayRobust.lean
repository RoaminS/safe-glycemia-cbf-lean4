module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import SafeGlycemia.Core

@[expose] public section
noncomputable section

namespace SafeGlycemia

/-! ## Section 1: Proof of Theorem 4 (Sampled-Data Pump Cycle & CGM Dropout Horizon) -/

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
  have _ := huk
  have _ := hB1a
  have _ := hB2a
  have hpos := (positivity_and_iob_conservation p hp hab hsol hdist hGa hXa hIa).1
  rcases hp with ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hp_valid : p.Valid := ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hSpos : 0 < p.Smax := lt_of_lt_of_le zero_lt_one hSmax
  let cu : ℝ := p.pumpScale * u_k
  have hcu_nn : 0 ≤ cu := mul_nonneg (by dsimp only [GlyParams.pumpScale]; positivity) huk
  have hstep1 : cu * (b - a) ≤ p.B1 (G a) (X a) (I a) := le_trans hstep (min_le_left _ _)
  have hstep2 : cu * (b - a) ≤ p.B2 (X a) (I a) := le_trans hstep (min_le_right _ _)
  -- Step 1: B2(t) + cu * (t - a) is nondecreasing on [a, b]
  have hB2_c : ContinuousOn (fun s => p.B2 (X s) (I s)) (Set.Icc a b) :=
    continuousOn_const.sub (continuousOn_const.mul ((hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)))
  let g2 : ℝ → ℝ := fun s => p.B2 (X s) (I s) + cu * (s - a)
  have hg2_c : ContinuousOn g2 (Set.Icc a b) :=
    hB2_c.add (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)
  have hg2_d : ∀ t ∈ Set.Ioo a b, HasDerivAt g2 (p.Smax * X t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s => cu * (s - a)) cu t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul cu
    have hsum : HasDerivAt g2 ((p.Smax * X t - p.pumpScale * u_k) + cu) t :=
      (hasDerivAt_B2 hp_valid hsol ht).add hlin
    have heq : (p.Smax * X t - p.pumpScale * u_k) + cu = p.Smax * X t := by dsimp only [cu]; ring
    rwa [heq] at hsum
  have hg2_mono : MonotoneOn g2 (Set.Icc a b) :=
    mono_on_Icc_of_deriv_nonneg hg2_c hg2_d fun t ht =>
      mul_nonneg (le_of_lt hSpos) (hpos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2.1
  have hB2_margin : ∀ t ∈ Set.Icc a b, cu * (b - t) ≤ p.B2 (X t) (I t) := by
    intro t ht
    have hle : g2 a ≤ g2 t := hg2_mono ⟨le_rfl, hab⟩ ht ht.1
    dsimp only [g2] at hle
    rw [sub_self, mul_zero, add_zero] at hle
    linarith
  have hB2_nn : ∀ t ∈ Set.Icc a b, 0 ≤ p.B2 (X t) (I t) := fun t ht =>
    le_trans (mul_nonneg hcu_nn (by linarith [ht.2])) (hB2_margin t ht)
  -- Step 2: Shifted auxiliary barrier psi(t) = B1(t) + cu*(t - a) - cu*(b - a) = B1(t) - cu*(b - t) >= 0
  let psi : ℝ → ℝ := fun s => p.B1 (G s) (X s) (I s) - cu * (b - s)
  have hB1_c : ContinuousOn (fun s => p.B1 (G s) (X s) (I s)) (Set.Icc a b) :=
    (continuousOn_log_div_const hGmin hsol.1 (fun t ht => (hpos t ht).1)).sub
      (continuousOn_const.mul ((hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)))
  have hpsi_c : ContinuousOn psi (Set.Icc a b) :=
    hB1_c.sub (continuousOn_const.mul (continuous_const.sub continuous_id).continuousOn)
  have hpsi_d : ∀ t ∈ Set.Ioo a b,
      HasDerivAt psi
        (p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s => cu * (b - s)) (-cu) t := by
      have h1 : HasDerivAt (fun s => b - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub b
      simpa using h1.const_mul cu
    have hsub : HasDerivAt psi
        ((p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t - p.pumpScale * u_k) - (-cu)) t :=
      (hasDerivAt_B1 hp_valid hsol ht (hpos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).1).sub hlin
    have heq : (p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t - p.pumpScale * u_k) - (-cu) =
        p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t := by
      dsimp only [cu]; ring
    rwa [heq] at hsub
  have hpsi_a : 0 ≤ psi a := by dsimp only [psi]; linarith
  have hpsi_nn : ∀ t ∈ Set.Icc a b, 0 ≤ psi t :=
    nonneg_of_exp_deriv_nonneg_on_neg (lam := 0) hab hpsi_c hpsi_d hpsi_a fun t ht hpsi_neg => by
      have ht_icc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hGt_pos : 0 < G t := (hpos t ht_icc).1
      have hXt_nn : 0 ≤ X t := (hpos t ht_icc).2.1
      have hB2_t : cu * (b - t) ≤ p.B2 (X t) (I t) := hB2_margin t ht_icc
      -- psi t < 0 implies B1(t) < cu*(b - t) <= B2(t), hence G(t) < Geq!
      have hlog_lt : Real.log (G t / p.Gmin) < Real.log (p.Geq / p.Gmin) := by
        dsimp only [psi, GlyParams.B1, GlyParams.B2] at hpsi_neg hB2_t; linarith
      have hGeq_pos : 0 < p.Geq := lt_trans hGmin hfe
      have hG_lt_Geq : G t < p.Geq := by
        have hdiv_lt : G t / p.Gmin < p.Geq / p.Gmin :=
          (Real.log_lt_log_iff (div_pos hGt_pos hGmin) (div_pos hGeq_pos hGmin)).mp hlog_lt
        exact (div_lt_div_iff_of_pos_right hGmin).mp hdiv_lt
      have hden : 0 < p.p1 + p.rmax := by linarith
      have hprod : (p.p1 + p.rmax) * G t ≤ p.p1 * p.Gb := by
        have h1 : G t ≤ p.p1 * p.Gb / (p.p1 + p.rmax) := by
          have h2 : p.Geq = p.p1 * p.Gb / (p.p1 + p.rmax) := by dsimp only [GlyParams.Geq]; ring
          linarith
        exact (le_div_iff₀' hden).mp h1
      have hdrift : 0 ≤ p.p1 * (p.Gb / G t - 1) - p.rmax := by
        have heq : p.p1 * (p.Gb / G t - 1) - p.rmax = (p.p1 * p.Gb - (p.p1 + p.rmax) * G t) / G t := by
          field_simp [ne_of_gt hGt_pos]; ring
        rw [heq]
        exact div_nonneg (by linarith) (le_of_lt hGt_pos)
      rcases hdist t ht with ⟨_, hDt, _, hkap_le, _, hrex_le⟩
      have hterm1 : 0 ≤ (p.Smax - (1 + kappa t)) * X t := mul_nonneg (by linarith) hXt_nn
      have hterm2 : 0 ≤ D t / G t := div_nonneg hDt (le_of_lt hGt_pos)
      rw [zero_mul, add_zero]
      linarith
  intro t ht
  have hGt_pos : 0 < G t := (hpos t ht).1
  have hPhi_nn : 0 ≤ p.iobPhi (X t) (I t) := (hpos t ht).2.2.2
  have hB1t : 0 ≤ p.B1 (G t) (X t) (I t) := by
    have h1 := hpsi_nn t ht
    dsimp only [psi] at h1
    have h2 : 0 ≤ cu * (b - t) := mul_nonneg hcu_nn (by linarith [ht.2])
    linarith
  have hlog_ge : 0 ≤ Real.log (G t / p.Gmin) := by
    dsimp only [GlyParams.B1] at hB1t
    nlinarith
  have h1_le : 1 ≤ G t / p.Gmin := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (G t / p.Gmin)) := Real.exp_le_exp.mpr hlog_ge
      _ = G t / p.Gmin := Real.exp_log (div_pos hGt_pos hGmin)
  exact ⟨hB2_nn t ht, hB1t, (le_div_iff₀' hGmin).mp h1_le |> fun h => by linarith⟩

/-! ## Section 2: Proof of Theorem 5 (Interstitial CGM Lag & Bounded Noise Tube) -/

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
  have _ := hM
  have _ := heps
  dsimp only
  let dLag := max (Gs a - G a) (M / k_cgm)
  let V : ℝ → ℝ := fun s => Gs s - G s - dLag
  have hVc : ContinuousOn V (Set.Icc a b) :=
    (hcgm.1.sub hGc).sub continuousOn_const
  have hVd : ∀ t ∈ Set.Ioo a b, HasDerivAt V (k_cgm * (G t - Gs t) - G' t) t := fun t ht =>
    ((hcgm.2 t ht).sub (hGd t ht)).sub_const dLag
  have hV_up := exp_upper_of_deriv_le (f := V) (f' := fun t => k_cgm * (G t - Gs t) - G' t)
    (M := -k_cgm) hab hVc hVd fun t ht => by
      dsimp only [V]
      have hd_ge : M ≤ k_cgm * dLag := by
        have h1 : M / k_cgm ≤ dLag := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk)
        rwa [mul_div_cancel₀ _ (ne_of_gt hk)] at h2
      linarith [hM_ge t ht]
  have hVa_le : V a ≤ 0 := by dsimp only [V, dLag]; linarith [le_max_left (Gs a - G a) (M / k_cgm)]
  have hlag : ∀ t ∈ Set.Icc a b, Gs t - G t ≤ dLag := by
    intro t ht
    have h1 := hV_up t ht
    have h2 : V a * Real.exp (-k_cgm * (t - a)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hVa_le (le_of_lt (Real.exp_pos _))
    dsimp only [V] at h1
    linarith
  refine ⟨hlag, ?_⟩
  intro t ht G_hat X0 I0 hnoise hGlb_pos
  have hGs_ge : G_hat - eps_cgm ≤ Gs t := by linarith [(abs_le.mp hnoise).2]
  have hGlb_le : G_hat - eps_cgm - dLag ≤ G t := by linarith [hlag t ht]
  refine ⟨hGlb_le, ?_⟩
  dsimp only [GlyParams.B1]
  have hGmin_pos : 0 < p.Gmin := hp.2.2.2.2.1
  have hlog_le : Real.log ((G_hat - eps_cgm - dLag) / p.Gmin) ≤ Real.log (G t / p.Gmin) :=
    Real.log_le_log (div_pos hGlb_pos hGmin_pos) (div_le_div_of_nonneg_right hGlb_le (le_of_lt hGmin_pos))
  linarith

/-! ## Section 3: Proof of Theorem 6 (Population Parametric Robustness Across Box `Theta`) -/

/-- Structural monotonicity inequalities across the population uncertainty box `InPopulationBox pw p`. -/
lemma population_box_monotonicity {pw p : GlyParams}
    (hpw : pw.Valid) (hfe_w : pw.ExerciseFeasible)
    (hp : p.Valid) (hbox : InPopulationBox pw p) :
    p.ExerciseFeasible ∧
    p.pumpScale ≤ pw.pumpScale ∧
    (∀ X I : ℝ, 0 ≤ X → 0 ≤ I → p.iobPhi X I ≤ pw.iobPhi X I) ∧
    (∀ G X I : ℝ, 0 < G → 0 ≤ X → 0 ≤ I → pw.B1 G X I ≤ p.B1 G X I) ∧
    (∀ X I : ℝ, 0 ≤ X → 0 ≤ I → pw.B2 X I ≤ p.B2 X I) := by
  rcases hpw with ⟨hp1w, hp2w, hp3w, hnw, hGminw, hGbw, hSmaxw, hrmaxw⟩
  rcases hp with ⟨hp1, hp2, hp3, hn, _, _, _, _⟩
  rcases hbox with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hSpos : 0 < pw.Smax := lt_of_lt_of_le zero_lt_one hSmaxw
  -- Geq monotonicity: pw.Geq <= p.Geq
  have hGeq_le : pw.Geq ≤ p.Geq := by
    dsimp only [GlyParams.Geq]
    rw [h8]
    have hden_w : 0 < pw.p1 + pw.rmax := by linarith
    have hden_p : 0 < p.p1 + pw.rmax := by linarith
    have hfrac : pw.p1 / (pw.p1 + pw.rmax) ≤ p.p1 / (p.p1 + pw.rmax) := by
      rw [div_le_div_iff₀ hden_w hden_p]
      nlinarith
    exact mul_le_mul hfrac h5 (by linarith [hGminw, hGbw]) (div_nonneg (le_of_lt hp1) (le_of_lt hden_p))
  have hfe_p : p.ExerciseFeasible := by
    dsimp only [GlyParams.ExerciseFeasible] at hfe_w ⊢
    rw [h6]; exact lt_of_lt_of_le hfe_w hGeq_le
  -- p3/(p2*n) monotonicity
  have hcoeff_le : p.p3 / (p.p2 * p.n) ≤ pw.p3 / (pw.p2 * pw.n) := by
    have hden_le : pw.p2 * pw.n ≤ p.p2 * p.n :=
      mul_le_mul h2 h4 (le_of_lt hnw) (le_of_lt hp2)
    calc p.p3 / (p.p2 * p.n)
        ≤ pw.p3 / (p.p2 * p.n) := div_le_div_of_nonneg_right h3 (le_of_lt (mul_pos hp2 hn))
      _ ≤ pw.p3 / (pw.p2 * pw.n) := div_le_div_of_nonneg_left (le_of_lt hp3w) (mul_pos hp2w hnw) hden_le
  have hps_le : p.pumpScale ≤ pw.pumpScale := by
    dsimp only [GlyParams.pumpScale]; rw [h7]
    exact mul_le_mul_of_nonneg_left hcoeff_le (le_of_lt hSpos)
  have hphi_le : ∀ X I : ℝ, 0 ≤ X → 0 ≤ I → p.iobPhi X I ≤ pw.iobPhi X I := by
    intro X I hX hI
    dsimp only [GlyParams.iobPhi]
    have hX_le : X / p.p2 ≤ X / pw.p2 := div_le_div_of_nonneg_left hX hp2w h2
    have hI_le : (p.p3 / (p.p2 * p.n)) * I ≤ (pw.p3 / (pw.p2 * pw.n)) * I :=
      mul_le_mul_of_nonneg_right hcoeff_le hI
    linarith
  refine ⟨hfe_p, hps_le, hphi_le, ?_, ?_⟩
  · intro G X I _hG hX hI
    dsimp only [GlyParams.B1]; rw [h6, h7]
    have := mul_le_mul_of_nonneg_left (hphi_le X I hX hI) (le_of_lt hSpos)
    linarith
  · intro X I hX hI
    dsimp only [GlyParams.B2]; rw [h6, h7]
    have hGeq_w_pos : 0 < pw.Geq := lt_trans hGminw hfe_w
    have hlog_le : Real.log (pw.Geq / pw.Gmin) ≤ Real.log (p.Geq / pw.Gmin) :=
      Real.log_le_log (div_pos hGeq_w_pos hGminw) (div_le_div_of_nonneg_right hGeq_le (le_of_lt hGminw))
    have := mul_le_mul_of_nonneg_left (hphi_le X I hX hI) (le_of_lt hSpos)
    linarith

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
  rcases population_box_monotonicity hpw hfe_w hp hbox with ⟨hfe_p, hps_le, _, hB1_le, hB2_le⟩
  have hB1a_p : 0 ≤ p.B1 (G a) (X a) (I a) := le_trans hB1w (hB1_le (G a) (X a) (I a) hGa hXa hIa)
  have hB2a_p : 0 ≤ p.B2 (X a) (I a) := le_trans hB2w (hB2_le (X a) (I a) hXa hIa)
  have hstep_p : p.pumpScale * u_k * (b - a) ≤ min (p.B1 (G a) (X a) (I a)) (p.B2 (X a) (I a)) := by
    have hmul : p.pumpScale * u_k * (b - a) ≤ pw.pumpScale * u_k * (b - a) := by
      have h1 := mul_le_mul_of_nonneg_right hps_le huk
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    exact le_trans hmul (le_trans hstep_w (min_le_min (hB1_le _ _ _ hGa hXa hIa) (hB2_le _ _ hXa hIa)))
  have hres := sampled_data_and_dropout_horizon p hp hfe_p huk hab hsol hdist hGa hXa hIa hB1a_p hB2a_p hstep_p
  refine ⟨hfe_p, fun t ht => ?_⟩
  rcases hres t ht with ⟨h1, h2, h3⟩
  rw [hbox.2.2.2.2.2.1] at h3
  exact ⟨h1, h2, h3⟩

/-! ## Section 4: Proof of Theorem 10 (Indefinite Multi-Cycle Closed-Loop AID Safety) -/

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
  rcases population_box_monotonicity hpw hfe_w hp hbox with ⟨hfe_p, hps_le, _, hB1_le, hB2_le⟩
  have hGmin_eq : p.Gmin = pw.Gmin := hbox.2.2.2.2.2.1
  -- Inductive state invariant at every update time τ k
  have hinv : ∀ k : ℕ,
      0 < G (τ k) ∧ 0 ≤ X (τ k) ∧ 0 ≤ I (τ k) ∧
      0 ≤ p.B1 (G (τ k)) (X (τ k)) (I (τ k)) ∧
      0 ≤ p.B2 (X (τ k)) (I (τ k)) := by
    intro k
    induction k with
    | zero => exact ⟨hG0, hX0, hI0, hB10, hB20⟩
    | succ k ih =>
      rcases ih with ⟨hGk, hXk, hIk, hB1k, hB2k⟩
      have hab : τ k ≤ τ (k + 1) := le_of_lt (hτ k)
      have hpos_k := (positivity_and_iob_conservation p hp hab (hsol k) (hdist k) hGk hXk hIk).1
      have hstep_p : p.pumpScale * u_seq k * (τ (k + 1) - τ k) ≤
          min (p.B1 (G (τ k)) (X (τ k)) (I (τ k))) (p.B2 (X (τ k)) (I (τ k))) := by
        rcases hctrl k with hu0 | hstep_w
        · rw [hu0, mul_zero, zero_mul]
          exact le_min hB1k hB2k
        · have hmul : p.pumpScale * u_seq k * (τ (k + 1) - τ k) ≤
              pw.pumpScale * u_seq k * (τ (k + 1) - τ k) := by
            have h1 := mul_le_mul_of_nonneg_right hps_le (hu k)
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hτ k])
          have hB1_gl : pw.B1 (G_lb k) (X (τ k)) (I (τ k)) ≤ p.B1 (G (τ k)) (X (τ k)) (I (τ k)) := by
            have h1 : pw.B1 (G_lb k) (X (τ k)) (I (τ k)) ≤ pw.B1 (G (τ k)) (X (τ k)) (I (τ k)) := by
              dsimp only [GlyParams.B1]
              have hGminw_pos : 0 < pw.Gmin := hpw.2.2.2.2.1
              have hlog := Real.log_le_log (div_pos (hGlb k).1 hGminw_pos)
                (div_le_div_of_nonneg_right (hGlb k).2 (le_of_lt hGminw_pos))
              linarith
            exact le_trans h1 (hB1_le (G (τ k)) (X (τ k)) (I (τ k)) hGk hXk hIk)
          have hB2_gl : pw.B2 (X (τ k)) (I (τ k)) ≤ p.B2 (X (τ k)) (I (τ k)) :=
            hB2_le (X (τ k)) (I (τ k)) hXk hIk
          exact le_trans hmul (le_trans hstep_w (min_le_min hB1_gl hB2_gl))
      have hcycle := sampled_data_and_dropout_horizon p hp hfe_p (hu k) hab (hsol k) (hdist k)
        hGk hXk hIk hB1k hB2k hstep_p
      have hend_mem : τ (k + 1) ∈ Set.Icc (τ k) (τ (k + 1)) := ⟨hab, le_rfl⟩
      rcases hpos_k (τ (k + 1)) hend_mem with ⟨hG1, hX1, hI1, _⟩
      rcases hcycle (τ (k + 1)) hend_mem with ⟨hB21, hB11, _⟩
      exact ⟨hG1, hX1, hI1, hB11, hB21⟩
  intro k t ht
  rcases hinv k with ⟨hGk, hXk, hIk, hB1k, hB2k⟩
  have hab : τ k ≤ τ (k + 1) := le_of_lt (hτ k)
  have hstep_p : p.pumpScale * u_seq k * (τ (k + 1) - τ k) ≤
      min (p.B1 (G (τ k)) (X (τ k)) (I (τ k))) (p.B2 (X (τ k)) (I (τ k))) := by
    rcases hctrl k with hu0 | hstep_w
    · rw [hu0, mul_zero, zero_mul]
      exact le_min hB1k hB2k
    · have hmul : p.pumpScale * u_seq k * (τ (k + 1) - τ k) ≤
          pw.pumpScale * u_seq k * (τ (k + 1) - τ k) := by
        have h1 := mul_le_mul_of_nonneg_right hps_le (hu k)
        exact mul_le_mul_of_nonneg_right h1 (by linarith [hτ k])
      have hB1_gl : pw.B1 (G_lb k) (X (τ k)) (I (τ k)) ≤ p.B1 (G (τ k)) (X (τ k)) (I (τ k)) := by
        have h1 : pw.B1 (G_lb k) (X (τ k)) (I (τ k)) ≤ pw.B1 (G (τ k)) (X (τ k)) (I (τ k)) := by
          dsimp only [GlyParams.B1]
          have hGminw_pos : 0 < pw.Gmin := hpw.2.2.2.2.1
          have hlog := Real.log_le_log (div_pos (hGlb k).1 hGminw_pos)
            (div_le_div_of_nonneg_right (hGlb k).2 (le_of_lt hGminw_pos))
          linarith
        exact le_trans h1 (hB1_le (G (τ k)) (X (τ k)) (I (τ k)) hGk hXk hIk)
      have hB2_gl : pw.B2 (X (τ k)) (I (τ k)) ≤ p.B2 (X (τ k)) (I (τ k)) :=
        hB2_le (X (τ k)) (I (τ k)) hXk hIk
      exact le_trans hmul (le_trans hstep_w (min_le_min hB1_gl hB2_gl))
  rcases sampled_data_and_dropout_horizon p hp hfe_p (hu k) hab (hsol k) (hdist k)
      hGk hXk hIk hB1k hB2k hstep_p t ht with ⟨h1, h2, h3⟩
  rw [hGmin_eq] at h3
  exact ⟨h1, h2, h3⟩

end SafeGlycemia
