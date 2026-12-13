module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import SafeGlycemia.Defs

@[expose] public section
noncomputable section

namespace SafeGlycemia

/-! ## Section 1: Elementary Calculus & Barrier Master Lemmas -/

/-- Monotonicity from non-negative interior derivatives on `[a, b]`. -/
lemma mono_on_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
  · rw [interior_Icc]
    exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hderiv t ht).deriv]
    exact hnn t ht

/-- Antitonicity from non-positive interior derivatives on `[a, b]`. -/
lemma anti_on_Icc_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
  · rw [interior_Icc]
    exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hderiv t ht).deriv]
    exact hnp t ht

/-- Exponential lower bound via integrating factor:
if `f' t ≥ -L * f t` on `(a, b)`, then `f a * exp (-L * (t - a)) ≤ f t` on `[a, b]`. -/
lemma exp_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Set.Ioo a b, -L * f t ≤ f' t) :
    ∀ t ∈ Set.Icc a b, f a * Real.exp (-L * (t - a)) ≤ f t := by
  let g : ℝ → ℝ := fun t => f t * Real.exp (L * (t - a))
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    hcont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hderiv_g : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g ((f' t + L * f t) * Real.exp (L * (t - a))) t := by
    intro t ht
    have hlin : HasDerivAt (fun x => L * (x - a)) L t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul L
    have hexp : HasDerivAt (fun x => Real.exp (L * (x - a))) (Real.exp (L * (t - a)) * L) t :=
      hlin.exp
    convert (hderiv t ht).mul hexp using 1
    ring
  have hmono : MonotoneOn g (Set.Icc a b) :=
    mono_on_Icc_of_deriv_nonneg hcont_g hderiv_g fun t ht =>
      mul_nonneg (by linarith [hge t ht]) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : g a ≤ g t := hmono ⟨le_rfl, hab⟩ ht ht.1
  dsimp only [g] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-L * (t - a))))
  have hcancel : Real.exp (L * (t - a)) * Real.exp (-L * (t - a)) = 1 := by
    rw [← Real.exp_add]
    have : L * (t - a) + -L * (t - a) = 0 := by ring
    rw [this, Real.exp_zero]
  calc f a * Real.exp (-L * (t - a))
      ≤ f t * Real.exp (L * (t - a)) * Real.exp (-L * (t - a)) := hmul
    _ = f t * (Real.exp (L * (t - a)) * Real.exp (-L * (t - a))) := by ring
    _ = f t := by rw [hcancel, mul_one]

/-- Exponential upper bound via integrating factor:
if `f' t ≤ M * f t` on `(a, b)`, then `f t ≤ f a * exp (M * (t - a))` on `[a, b]`. -/
lemma exp_upper_of_deriv_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hle_d : ∀ t ∈ Set.Ioo a b, f' t ≤ M * f t) :
    ∀ t ∈ Set.Icc a b, f t ≤ f a * Real.exp (M * (t - a)) := by
  let g : ℝ → ℝ := fun t => f t * Real.exp (-M * (t - a))
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    hcont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hderiv_g : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g ((f' t - M * f t) * Real.exp (-M * (t - a))) t := by
    intro t ht
    have hlin : HasDerivAt (fun x => -M * (x - a)) (-M) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-M)
    have hexp : HasDerivAt (fun x => Real.exp (-M * (x - a))) (Real.exp (-M * (t - a)) * (-M)) t :=
      hlin.exp
    convert (hderiv t ht).mul hexp using 1
    ring
  have hanti : AntitoneOn g (Set.Icc a b) :=
    anti_on_Icc_of_deriv_nonpos hcont_g hderiv_g fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hle_d t ht]) (le_of_lt (Real.exp_pos _))
  intro t ht
  have hle : g t ≤ g a := hanti ⟨le_rfl, hab⟩ ht ht.1
  dsimp only [g] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (M * (t - a))))
  have hcancel : Real.exp (-M * (t - a)) * Real.exp (M * (t - a)) = 1 := by
    rw [← Real.exp_add]
    have : -M * (t - a) + M * (t - a) = 0 := by ring
    rw [this, Real.exp_zero]
  calc f t = f t * (Real.exp (-M * (t - a)) * Real.exp (M * (t - a))) := by rw [hcancel, mul_one]
    _ = f t * Real.exp (-M * (t - a)) * Real.exp (M * (t - a)) := by ring
    _ ≤ f a * Real.exp (M * (t - a)) := hmul

/-- First-exit derivative sign lemma: if `f` is strictly positive on `[a, t₀)`, vanishes at `t₀`,
and has derivative `d` at `t₀`, then `d ≤ 0`. -/
lemma first_zero_deriv_nonpos {f : ℝ → ℝ} {a t₀ d : ℝ} (hat : a < t₀)
    (hpos : ∀ t ∈ Set.Ico a t₀, 0 < f t) (hzero : f t₀ = 0)
    (hd : HasDerivAt f d t₀) : d ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd
  rw [Metric.tendsto_nhds] at htend
  have hev := htend d hgt
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  rcases hev with ⟨δ, hδpos, hδ⟩
  let h : ℝ := -min (δ / 2) ((t₀ - a) / 2)
  have hh_neg : h < 0 := by
    dsimp only [h]
    have : 0 < min (δ / 2) ((t₀ - a) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hh_mem : h ∈ Metric.ball (0 : ℝ) δ ∩ ({0} : Set ℝ)ᶜ := by
    refine ⟨?_, ne_of_lt hh_neg⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hh_neg]
    dsimp only [h]
    have : min (δ / 2) ((t₀ - a) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hdist : dist (h⁻¹ • (f (t₀ + h) - f t₀)) d < d := hδ hh_mem
  rw [Real.dist_eq, smul_eq_mul] at hdist
  have hslope_pos : 0 < h⁻¹ * (f (t₀ + h) - f t₀) := by
    have habs := abs_lt.mp hdist
    linarith
  rw [hzero, sub_zero] at hslope_pos
  have hth_mem : t₀ + h ∈ Set.Ico a t₀ := by
    refine ⟨?_, by linarith⟩
    dsimp only [h]
    have : min (δ / 2) ((t₀ - a) / 2) ≤ (t₀ - a) / 2 := min_le_right _ _
    linarith
  have hf_pos : 0 < f (t₀ + h) := hpos (t₀ + h) hth_mem
  have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
  have hprod_neg : h⁻¹ * f (t₀ + h) < 0 := mul_neg_of_neg_of_pos hinv_neg hf_pos
  linarith

/-- Master regional CBF non-negativity lemma:
if `f` is continuous on `[a, b]`, `0 ≤ f a`, differentiable on `(a, b)`, and
`0 ≤ f' t + lam * f t` whenever `t ∈ (a, b)` and `f t < 0`, then `0 ≤ f t` for all `t ∈ [a, b]`. -/
lemma nonneg_of_exp_deriv_nonneg_on_neg {f f' : ℝ → ℝ} {a b lam : ℝ} (_hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hfa : 0 ≤ f a)
    (hcond : ∀ t ∈ Set.Ioo a b, f t < 0 → 0 ≤ f' t + lam * f t) :
    ∀ t ∈ Set.Icc a b, 0 ≤ f t := by
  intro tStar htStar
  by_contra hlt
  push Not at hlt
  have ha_lt : a < tStar := lt_of_le_of_ne htStar.1 (fun heq => by rw [← heq] at hlt; linarith)
  have hsub : Set.Icc a tStar ⊆ Set.Icc a b := Set.Icc_subset_Icc_right htStar.2
  have hcont_sub : ContinuousOn f (Set.Icc a tStar) := hcont.mono hsub
  let S : Set ℝ := Set.Icc a tStar ∩ f ⁻¹' Set.Ici 0
  have hS_closed : IsClosed S := hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hx => hx.1)
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, le_of_lt ha_lt⟩, hfa⟩
  obtain ⟨t0, ht0_mem, ht0_max⟩ := hS_compact.exists_isMaxOn hS_ne continuousOn_id
  have ht0_lt : t0 < tStar := lt_of_le_of_ne ht0_mem.1.2 (fun heq => by
    have h0 : 0 ≤ f t0 := ht0_mem.2
    rw [heq] at h0; linarith)
  have hneg_ioo : ∀ s ∈ Set.Ioo t0 tStar, f s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨le_trans ht0_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, hge⟩
    have hle : s ≤ t0 := ht0_max hs_mem
    linarith [hs.1]
  have hft0_eq : f t0 = 0 := by
    apply le_antisymm _ ht0_mem.2
    by_contra hpos
    push Not at hpos
    have hcw := Metric.continuousWithinAt_iff.mp (hcont_sub t0 ht0_mem.1) (f t0 / 2) (by linarith)
    rcases hcw with ⟨δ, hδpos, hδ⟩
    let y : ℝ := t0 + min (δ / 2) ((tStar - t0) / 2)
    have hmin_pos : 0 < min (δ / 2) ((tStar - t0) / 2) := lt_min (by linarith) (by linarith)
    have hy_ioo : y ∈ Set.Ioo t0 tStar := by
      refine ⟨by dsimp only [y]; linarith, ?_⟩
      dsimp only [y]
      have : min (δ / 2) ((tStar - t0) / 2) ≤ (tStar - t0) / 2 := min_le_right _ _
      linarith
    have hy_icc : y ∈ Set.Icc a tStar := ⟨le_trans ht0_mem.1.1 (le_of_lt hy_ioo.1), le_of_lt hy_ioo.2⟩
    have hy_dist : dist y t0 < δ := by
      rw [Real.dist_eq, abs_of_pos (by dsimp only [y]; linarith)]
      dsimp only [y]
      have : min (δ / 2) ((tStar - t0) / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hfy_dist : dist (f y) (f t0) < f t0 / 2 := hδ hy_icc hy_dist
    rw [Real.dist_eq] at hfy_dist
    have hfy_pos : 0 < f y := by linarith [(abs_lt.mp hfy_dist).1]
    have hfy_neg : f y < 0 := hneg_ioo y hy_ioo
    linarith
  have hsub2 : Set.Icc t0 tStar ⊆ Set.Icc a b :=
    fun s hs => ⟨le_trans ht0_mem.1.1 hs.1, le_trans hs.2 htStar.2⟩
  have hlow := exp_lower_of_deriv_ge (f := f) (f' := f') (a := t0) (b := tStar) (L := lam)
    (le_of_lt ht0_lt) (hcont.mono hsub2)
    (fun s hs => hderiv s ⟨lt_of_le_of_lt ht0_mem.1.1 hs.1, lt_of_lt_of_le hs.2 htStar.2⟩)
    (fun s hs => by
      have h1 := hcond s ⟨lt_of_le_of_lt ht0_mem.1.1 hs.1, lt_of_lt_of_le hs.2 htStar.2⟩ (hneg_ioo s hs)
      linarith)
  have hend := hlow tStar ⟨le_of_lt ht0_lt, le_rfl⟩
  rw [hft0_eq, zero_mul] at hend
  linarith

/-- Continuity of `Real.log (G t / c)` when `G` is continuous and strictly positive on `[a, b]`. -/
lemma continuousOn_log_div_const {G : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hGc : ContinuousOn G (Set.Icc a b)) (hGpos : ∀ t ∈ Set.Icc a b, 0 < G t) :
    ContinuousOn (fun t => Real.log (G t / c)) (Set.Icc a b) := by
  intro t ht
  have hdiv : ContinuousWithinAt (fun s => G s / c) (Set.Icc a b) t :=
    (hGc t ht).div_const c
  exact ContinuousAt.comp_continuousWithinAt (f := fun s => G s / c) (g := Real.log)
    (Real.continuousAt_log (ne_of_gt (div_pos (hGpos t ht) hc))) hdiv

/-- Derivative of `Real.log (G t / c)` equals `g' / G t` when `G t > 0` and `c > 0`. -/
lemma hasDerivAt_log_div_const {G : ℝ → ℝ} {g' t c : ℝ} (hc : 0 < c) (hGt : 0 < G t)
    (hGd : HasDerivAt G g' t) :
    HasDerivAt (fun s => Real.log (G s / c)) (g' / G t) t := by
  have hdiv : HasDerivAt (fun s => G s / c) (g' / c) t := hGd.div_const c
  have hcomp : HasDerivAt (fun s => Real.log (G s / c)) ((g' / c) / (G t / c)) t :=
    hdiv.log (ne_of_gt (div_pos hGt hc))
  have heq : (g' / c) / (G t / c) = g' / G t := by
    field_simp [ne_of_gt hGt, ne_of_gt hc]
  rwa [heq] at hcomp

/-! ## Section 2: Proof of Theorem 1 (Positivity & Exact IOB Conservation) -/

/-- Auxiliary positivity of `I(t) ≥ 0` and `X(t) ≥ 0` along any Bergman trajectory with `u ≥ 0`. -/
lemma xi_nonneg_of_sol {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hu : ∀ t ∈ Set.Ioo a b, 0 ≤ u t)
    (hXa : 0 ≤ X a) (hIa : 0 ≤ I a) :
    ∀ t ∈ Set.Icc a b, 0 ≤ X t ∧ 0 ≤ I t := by
  rcases hp with ⟨_, hp2, hp3, hn, _, _, _, _⟩
  rcases hsol with ⟨_, hXc, hIc, hderiv⟩
  have hI_low := exp_lower_of_deriv_ge (f := I) (f' := fun t => p.dIdt (u t) (I t)) (L := p.n)
    hab hIc (fun t ht => (hderiv t ht).2.2) (fun t ht => by
      dsimp only [GlyParams.dIdt]; linarith [hu t ht])
  have hI_nn : ∀ t ∈ Set.Icc a b, 0 ≤ I t := fun t ht =>
    (mul_nonneg hIa (le_of_lt (Real.exp_pos _))).trans (hI_low t ht)
  have hX_low := exp_lower_of_deriv_ge (f := X) (f' := fun t => p.dXdt (X t) (I t)) (L := p.p2)
    hab hXc (fun t ht => (hderiv t ht).2.1) (fun t ht => by
      dsimp only [GlyParams.dXdt]
      have hIt := hI_nn t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      nlinarith)
  intro t ht
  exact ⟨(mul_nonneg hXa (le_of_lt (Real.exp_pos _))).trans (hX_low t ht), hI_nn t ht⟩

/-- Auxiliary strict positivity `G(t) > 0` on `[a, b)` whenever `G a > 0` and `D(t) ≥ 0`
(no upper bound on `kappa`, `r_ex`, or `X` required). -/
lemma g_pos_ico_of_sol {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ}
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hD : ∀ t ∈ Set.Ioo a b, 0 ≤ D t) (hGa : 0 < G a) :
    ∀ t ∈ Set.Ico a b, 0 < G t := by
  rcases hp with ⟨hp1, _, _, _, hGmin, hGb, _, _⟩
  rcases hsol with ⟨hGc, _, _, hderiv⟩
  have hGb_pos : 0 < p.Gb := lt_trans hGmin hGb
  intro tStar htStar
  by_contra hle
  push Not at hle
  have ha_lt : a < tStar := lt_of_le_of_ne htStar.1 (fun heq => by rw [← heq] at hle; linarith)
  have hsub : Set.Icc a tStar ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (le_of_lt htStar.2)
  have hcont_sub : ContinuousOn G (Set.Icc a tStar) := hGc.mono hsub
  let Z : Set ℝ := Set.Icc a tStar ∩ G ⁻¹' Set.Iic 0
  have hZ_closed : IsClosed Z := hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed (fun _ hx => hx.1)
  have hZ_ne : Z.Nonempty := ⟨tStar, ⟨le_of_lt ha_lt, le_rfl⟩, hle⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := hZ_compact.exists_isMinOn hZ_ne continuousOn_id
  have ha_lt_t0 : a < t0 := lt_of_le_of_ne ht0_mem.1.1 (fun heq => by
    have h0 : G t0 ≤ 0 := ht0_mem.2
    rw [← heq] at h0; linarith)
  have ht0_lt_b : t0 < b := lt_of_le_of_lt ht0_mem.1.2 htStar.2
  have hpos_ico : ∀ s ∈ Set.Ico a t0, 0 < G s := by
    intro s hs
    by_contra hnp
    push Not at hnp
    have hs_mem : s ∈ Z := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht0_mem.1.2⟩, hnp⟩
    have hle_min : t0 ≤ s := ht0_min hs_mem
    linarith [hs.2]
  have hGt0_zero : G t0 = 0 := by
    apply le_antisymm ht0_mem.2
    by_contra hneg
    push Not at hneg
    have hcw := Metric.continuousWithinAt_iff.mp (hcont_sub t0 ht0_mem.1) (-G t0 / 2) (by linarith)
    rcases hcw with ⟨δ, hδpos, hδ⟩
    let y : ℝ := t0 - min (δ / 2) ((t0 - a) / 2)
    have hmin_pos : 0 < min (δ / 2) ((t0 - a) / 2) := lt_min (by linarith) (by linarith)
    have hy_ico : y ∈ Set.Ico a t0 := by
      refine ⟨?_, by dsimp only [y]; linarith⟩
      dsimp only [y]
      have : min (δ / 2) ((t0 - a) / 2) ≤ (t0 - a) / 2 := min_le_right _ _
      linarith
    have hy_icc : y ∈ Set.Icc a tStar := ⟨hy_ico.1, le_trans (le_of_lt hy_ico.2) ht0_mem.1.2⟩
    have hy_dist : dist y t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (by dsimp only [y]; linarith)]
      dsimp only [y]
      have : min (δ / 2) ((t0 - a) / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hGy_dist : dist (G y) (G t0) < -G t0 / 2 := hδ hy_icc hy_dist
    rw [Real.dist_eq] at hGy_dist
    have hGy_neg : G y < 0 := by linarith [(abs_lt.mp hGy_dist).2]
    linarith [hpos_ico y hy_ico]
  have hnp : p.dGdt (kappa t0) (r_ex t0) (D t0) (G t0) (X t0) ≤ 0 :=
    first_zero_deriv_nonpos ha_lt_t0 hpos_ico hGt0_zero (hderiv t0 ⟨ha_lt_t0, ht0_lt_b⟩).1
  dsimp only [GlyParams.dGdt] at hnp
  rw [hGt0_zero, sub_zero, mul_zero, sub_zero] at hnp
  have hDt0 := hD t0 ⟨ha_lt_t0, ht0_lt_b⟩
  nlinarith

/-- Clean strict positivity `G(t) > 0` on ALL of `[a, b]` (including the endpoint `b`)
using `DisturbancesValid` and boundedness of continuous `X` on compact `[a, b]`. -/
lemma g_pos_of_valid_dist {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b)
    (hdist : DisturbancesValid p u D kappa r_ex a b)
    (hGa : 0 < G a) (hXa : 0 ≤ X a) (hIa : 0 ≤ I a) :
    ∀ t ∈ Set.Icc a b, 0 < G t := by
  have hxi := xi_nonneg_of_sol hp hab hsol (fun t ht => (hdist t ht).1) hXa hIa
  have hG_pos_ico := g_pos_ico_of_sol hp hsol (fun t ht => (hdist t ht).2.1) hGa
  rcases hp with ⟨hp1, _, _, _, hGmin, hGb, hSmax, _⟩
  rcases hsol with ⟨hGc, hXc, _, hderiv⟩
  have hGb_pos : 0 < p.Gb := lt_trans hGmin hGb
  obtain ⟨BX, hBX⟩ := isCompact_Icc.exists_bound_of_continuousOn hXc
  let M : ℝ := max 0 BX
  have hX_le : ∀ t ∈ Set.Icc a b, X t ≤ M := fun t ht =>
    (le_abs_self (X t)).trans ((by simpa [Real.norm_eq_abs] using hBX t ht : |X t| ≤ BX).trans (le_max_right _ _))
  let L : ℝ := p.p1 + p.Smax * M + p.rmax
  have hG_low := exp_lower_of_deriv_ge (f := G) (f' := fun t => p.dGdt (kappa t) (r_ex t) (D t) (G t) (X t)) (L := L)
    hab hGc (fun t ht => (hderiv t ht).1) (fun t ht => by
      have ht_icc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hGt_pos : 0 < G t := hG_pos_ico t ⟨le_of_lt ht.1, ht.2⟩
      have hXt_nn : 0 ≤ X t := (hxi t ht_icc).1
      have hXt_le : X t ≤ M := hX_le t ht_icc
      rcases hdist t ht with ⟨_, hDt, _, hkap_le, _, hrex_le⟩
      dsimp only [GlyParams.dGdt, L]
      have h1 : (1 + kappa t) * X t ≤ p.Smax * M :=
        mul_le_mul hkap_le hXt_le hXt_nn (by linarith)
      nlinarith)
  intro t ht
  exact lt_of_lt_of_le (mul_pos hGa (Real.exp_pos _)) (hG_low t ht)

/-- Derivative of `iobPhi` along any Bergman 3-ODE trajectory. -/
lemma hasDerivAt_iobPhi {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b t : ℝ}
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => p.iobPhi (X s) (I s)) (-X t + (p.p3 / (p.p2 * p.n)) * u t) t := by
  rcases hp with ⟨_, hp2, _, hn, _, _, _, _⟩
  have hXd := (hsol.2.2.2 t ht).2.1
  have hId := (hsol.2.2.2 t ht).2.2
  have h1 : HasDerivAt (fun s => X s / p.p2) (p.dXdt (X t) (I t) / p.p2) t := hXd.div_const p.p2
  have h2 : HasDerivAt (fun s => (p.p3 / (p.p2 * p.n)) * I s)
      ((p.p3 / (p.p2 * p.n)) * p.dIdt (u t) (I t)) t := hId.const_mul (p.p3 / (p.p2 * p.n))
  have hsum : HasDerivAt (fun s => p.iobPhi (X s) (I s))
      (p.dXdt (X t) (I t) / p.p2 + (p.p3 / (p.p2 * p.n)) * p.dIdt (u t) (I t)) t := h1.add h2
  have heq : p.dXdt (X t) (I t) / p.p2 + (p.p3 / (p.p2 * p.n)) * p.dIdt (u t) (I t) =
      -X t + (p.p3 / (p.p2 * p.n)) * u t := by
    dsimp only [GlyParams.dXdt, GlyParams.dIdt]
    field_simp [ne_of_gt hp2, ne_of_gt hn]
    ring
  rwa [heq] at hsum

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
  have hxi := xi_nonneg_of_sol hp hab hsol (fun t ht => (hdist t ht).1) hXa hIa
  have hGpos := g_pos_of_valid_dist hp hab hsol hdist hGa hXa hIa
  have hphi_d : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => p.iobPhi (X s) (I s)) (-X t + (p.p3 / (p.p2 * p.n)) * u t) t :=
    fun t ht => hasDerivAt_iobPhi hp hsol ht
  refine ⟨?_, hphi_d, ?_⟩
  · intro t ht
    rcases hxi t ht with ⟨hXt, hIt⟩
    rcases hp with ⟨_, hp2, hp3, hn, _, _, _, _⟩
    refine ⟨hGpos t ht, hXt, hIt, ?_⟩
    dsimp only [GlyParams.iobPhi]
    exact add_nonneg (div_nonneg hXt (le_of_lt hp2))
      (mul_nonneg (div_nonneg (le_of_lt hp3) (le_of_lt (mul_pos hp2 hn))) hIt)
  · intro hu0
    have hphi_c : ContinuousOn (fun s => p.iobPhi (X s) (I s)) (Set.Icc a b) :=
      (hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)
    have hanti : AntitoneOn (fun s => p.iobPhi (X s) (I s)) (Set.Icc a b) :=
      anti_on_Icc_of_deriv_nonpos hphi_c hphi_d fun t ht => by
        rw [hu0 t ht, mul_zero, add_zero]
        linarith [(hxi t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).1]
    intro t ht
    exact hanti ⟨le_rfl, hab⟩ ht ht.1

/-! ## Section 3: Proof of Theorem 2 (Continuous Twin IOB-HOCBF Safety & Zero Deadlock) -/

/-- Exact derivative of `B2(X(t), I(t))` equals `Smax * X(t) - pumpScale * u(t)`. -/
lemma hasDerivAt_B2 {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b t : ℝ}
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => p.B2 (X s) (I s)) (p.Smax * X t - p.pumpScale * u t) t := by
  have hphi := hasDerivAt_iobPhi hp hsol ht
  have h1 : HasDerivAt (fun s => p.B2 (X s) (I s))
      (-(p.Smax * (-X t + (p.p3 / (p.p2 * p.n)) * u t))) t :=
    (hphi.const_mul p.Smax).const_sub (Real.log (p.Geq / p.Gmin))
  have heq : -(p.Smax * (-X t + (p.p3 / (p.p2 * p.n)) * u t)) = p.Smax * X t - p.pumpScale * u t := by
    dsimp only [GlyParams.pumpScale]; ring
  rwa [heq] at h1

/-- Exact derivative of `B1(G(t), X(t), I(t))` along a positive Bergman trajectory. -/
lemma hasDerivAt_B1 {p : GlyParams} (hp : p.Valid)
    {u D kappa r_ex G X I : ℝ → ℝ} {a b t : ℝ}
    (hsol : IsBergmanSol p u D kappa r_ex G X I a b) (ht : t ∈ Set.Ioo a b) (hGt : 0 < G t) :
    HasDerivAt (fun s => p.B1 (G s) (X s) (I s))
      (p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t - p.pumpScale * u t) t := by
  have hlog := hasDerivAt_log_div_const hp.2.2.2.2.1 hGt (hsol.2.2.2 t ht).1
  have hphi := (hasDerivAt_iobPhi hp hsol ht).const_mul p.Smax
  have hsub : HasDerivAt (fun s => p.B1 (G s) (X s) (I s))
      (p.dGdt (kappa t) (r_ex t) (D t) (G t) (X t) / G t - p.Smax * (-X t + (p.p3 / (p.p2 * p.n)) * u t)) t :=
    hlog.sub hphi
  have heq : p.dGdt (kappa t) (r_ex t) (D t) (G t) (X t) / G t -
      p.Smax * (-X t + (p.p3 / (p.p2 * p.n)) * u t) =
      p.p1 * (p.Gb / G t - 1) + (p.Smax - (1 + kappa t)) * X t - r_ex t + D t / G t - p.pumpScale * u t := by
    dsimp only [GlyParams.dGdt, GlyParams.pumpScale]
    field_simp [ne_of_gt hGt]
    ring
  rwa [heq] at hsub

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
  have hpos := (positivity_and_iob_conservation p hp hab hsol hdist hGa hXa hIa).1
  rcases hp with ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hp_valid : p.Valid := ⟨hp1, hp2, hp3, hn, hGmin, hGb, hSmax, hrmax⟩
  have hSpos : 0 < p.Smax := lt_of_lt_of_le zero_lt_one hSmax
  have hps_pos : 0 < p.pumpScale := by
    dsimp only [GlyParams.pumpScale]; positivity
  -- Step 1: Forward invariance of B2(X(t), I(t)) >= 0
  have hB2_c : ContinuousOn (fun s => p.B2 (X s) (I s)) (Set.Icc a b) :=
    continuousOn_const.sub (continuousOn_const.mul ((hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)))
  have hB2_low := exp_lower_of_deriv_ge (f := fun s => p.B2 (X s) (I s))
    (f' := fun s => p.Smax * X s - p.pumpScale * u s) (L := lam2) hab hB2_c
    (fun t ht => hasDerivAt_B2 hp_valid hsol ht)
    (fun t ht => by
      have hu_le := hcap t ht
      have hmul := mul_le_mul_of_nonneg_left hu_le (le_of_lt hps_pos)
      have heq : p.pumpScale * p.uCap lam2 (X t) (I t) = p.Smax * X t + lam2 * p.B2 (X t) (I t) := by
        dsimp only [GlyParams.pumpScale, GlyParams.uCap]
        field_simp [ne_of_gt hp2, ne_of_gt hp3, ne_of_gt hn, ne_of_gt hSpos]
      linarith)
  have hB2_nn : ∀ t ∈ Set.Icc a b, 0 ≤ p.B2 (X t) (I t) := fun t ht =>
    (mul_nonneg hB2a (le_of_lt (Real.exp_pos _))).trans (hB2_low t ht)
  -- Step 2: Forward invariance of B1(G(t), X(t), I(t)) >= 0 via master regional CBF lemma
  have hB1_c : ContinuousOn (fun s => p.B1 (G s) (X s) (I s)) (Set.Icc a b) :=
    (continuousOn_log_div_const hGmin hsol.1 (fun t ht => (hpos t ht).1)).sub
      (continuousOn_const.mul ((hsol.2.1.div_const p.p2).add (continuousOn_const.mul hsol.2.2.1)))
  have hB1_nn : ∀ t ∈ Set.Icc a b, 0 ≤ p.B1 (G t) (X t) (I t) :=
    nonneg_of_exp_deriv_nonneg_on_neg (lam := lam1) hab hB1_c
      (fun t ht => hasDerivAt_B1 hp_valid hsol ht (hpos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).1)
      hB1a
      (fun t ht hB1_neg => by
        have ht_icc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hGt_pos : 0 < G t := (hpos t ht_icc).1
        have hXt_nn : 0 ≤ X t := (hpos t ht_icc).2.1
        have hB2_t : 0 ≤ p.B2 (X t) (I t) := hB2_nn t ht_icc
        -- Since B1 < 0 <= B2, log(G/Gmin) < log(Geq/Gmin), hence G < Geq
        have hlog_lt : Real.log (G t / p.Gmin) < Real.log (p.Geq / p.Gmin) := by
          dsimp only [GlyParams.B1, GlyParams.B2] at hB1_neg hB2_t; linarith
        have hGeq_pos : 0 < p.Geq := lt_trans hGmin hfe
        have hG_lt_Geq : G t < p.Geq := by
          have hdiv_lt : G t / p.Gmin < p.Geq / p.Gmin :=
            (Real.log_lt_log_iff (div_pos hGt_pos hGmin) (div_pos hGeq_pos hGmin)).mp hlog_lt
          exact (div_lt_div_iff_of_pos_right hGmin).mp hdiv_lt
        have hu_le := hnadir t ht (le_of_lt hG_lt_Geq)
        have hmul := mul_le_mul_of_nonneg_left hu_le (le_of_lt hps_pos)
        have heq : p.pumpScale * p.uNadir lam1 (G t) (X t) (I t) =
            p.p1 * (p.Gb / G t - 1) - p.rmax + lam1 * p.B1 (G t) (X t) (I t) := by
          dsimp only [GlyParams.pumpScale, GlyParams.uNadir]
          field_simp [ne_of_gt hp2, ne_of_gt hp3, ne_of_gt hn, ne_of_gt hSpos]
        rcases hdist t ht with ⟨_, hDt, _, hkap_le, _, hrex_le⟩
        have hterm1 : 0 ≤ (p.Smax - (1 + kappa t)) * X t := mul_nonneg (by linarith) hXt_nn
        have hterm2 : 0 ≤ D t / G t := div_nonneg hDt (le_of_lt hGt_pos)
        linarith)
  refine ⟨?_, ?_⟩
  · intro t ht
    have hGt_pos : 0 < G t := (hpos t ht).1
    have hPhi_nn : 0 ≤ p.iobPhi (X t) (I t) := (hpos t ht).2.2.2
    have hB1t : 0 ≤ p.B1 (G t) (X t) (I t) := hB1_nn t ht
    have hlog_ge : p.Smax * p.iobPhi (X t) (I t) ≤ Real.log (G t / p.Gmin) := by
      dsimp only [GlyParams.B1] at hB1t; linarith
    have hexp_le : Real.exp (p.Smax * p.iobPhi (X t) (I t)) ≤ G t / p.Gmin := by
      calc Real.exp (p.Smax * p.iobPhi (X t) (I t))
          ≤ Real.exp (Real.log (G t / p.Gmin)) := Real.exp_le_exp.mpr hlog_ge
        _ = G t / p.Gmin := Real.exp_log (div_pos hGt_pos hGmin)
    have hnadir_bound : p.Gmin * Real.exp (p.Smax * p.iobPhi (X t) (I t)) ≤ G t :=
      (le_div_iff₀' hGmin).mp hexp_le
    have h1_le_exp : 1 ≤ Real.exp (p.Smax * p.iobPhi (X t) (I t)) :=
      Real.one_le_exp (mul_nonneg (le_of_lt hSpos) hPhi_nn)
    exact ⟨hB2_nn t ht, hB1t, hnadir_bound, by nlinarith⟩
  · -- Zero-deadlock unilateral feasibility of u = 0
    intro G0 X0 I0 hG0 hX0 hB10 hB20
    refine ⟨?_, ?_⟩
    · dsimp only [GlyParams.uCap]
      exact mul_nonneg (by positivity)
        (add_nonneg hX0 (mul_nonneg (div_nonneg hlam2 (le_of_lt hSpos)) hB20))
    · intro hG0_le
      dsimp only [GlyParams.uNadir]
      have hGeq_def : p.Geq = (p.p1 / (p.p1 + p.rmax)) * p.Gb := rfl
      have hden : 0 < p.p1 + p.rmax := by linarith
      have hprod : (p.p1 + p.rmax) * G0 ≤ p.p1 * p.Gb := by
        have h1 : G0 ≤ p.p1 * p.Gb / (p.p1 + p.rmax) := by
          rw [hGeq_def] at hG0_le
          linarith [show (p.p1 / (p.p1 + p.rmax)) * p.Gb = p.p1 * p.Gb / (p.p1 + p.rmax) by ring]
        exact (le_div_iff₀' hden).mp h1
      have hdrift : 0 ≤ p.p1 * (p.Gb / G0 - 1) - p.rmax := by
        have heq : p.p1 * (p.Gb / G0 - 1) - p.rmax = (p.p1 * p.Gb - (p.p1 + p.rmax) * G0) / G0 := by
          field_simp [ne_of_gt hG0]; ring
        rw [heq]
        exact div_nonneg (by linarith) (le_of_lt hG0)
      exact mul_nonneg (by positivity) (add_nonneg hdrift (mul_nonneg hlam1 hB10))

/-! ## Section 4: Proof of Theorem 3 (Closed-Form CBF-QP Minimal-Intervention Optimality) -/

/-- **Theorem 3 (Closed-Form CBF-QP Minimal-Intervention Optimality):** -/
theorem cbf_qp_minimal_override_optimality
    (u_nom u_max u_cbf : ℝ) (humax : 0 ≤ u_max) (hucbf : 0 ≤ u_cbf) :
    let u_star := GlyParams.cbfQpFilter u_nom u_max u_cbf
    (0 ≤ u_star ∧ u_star ≤ u_max ∧ u_star ≤ u_cbf) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ u_max → u ≤ u_cbf →
      (u_star - u_nom) ^ 2 ≤ (u - u_nom) ^ 2) ∧
    (0 ≤ u_nom → u_nom ≤ u_max → u_nom ≤ u_cbf → u_star = u_nom) := by
  dsimp only [GlyParams.cbfQpFilter]
  let cap := min u_max u_cbf
  have hcap_nn : 0 ≤ cap := le_min humax hucbf
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_max_left _ _, ?_, ?_⟩
    · exact max_le humax (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact max_le hucbf (le_trans (min_le_right _ _) (min_le_right _ _))
  · intro u hu0 humax_u hucbf_u
    have hu_le : u ≤ cap := le_min humax_u hucbf_u
    by_cases h1 : u_nom ≤ 0
    · have hstar : max 0 (min u_nom cap) = 0 := by
        rw [min_eq_left (le_trans h1 hcap_nn), max_eq_left h1]
      rw [hstar]; nlinarith
    · by_cases h2 : u_nom ≤ cap
      · have hstar : max 0 (min u_nom cap) = u_nom := by
          rw [min_eq_left h2, max_eq_right (le_of_not_ge h1)]
        rw [hstar, sub_self, sq]; nlinarith [sq_nonneg (u - u_nom)]
      · have hstar : max 0 (min u_nom cap) = cap := by
          rw [min_eq_right (le_of_not_ge h2), max_eq_right hcap_nn]
        rw [hstar]; nlinarith
  · intro h0 h1 h2
    have hle : u_nom ≤ cap := le_min h1 h2
    rw [min_eq_left hle, max_eq_right h0]

end SafeGlycemia
