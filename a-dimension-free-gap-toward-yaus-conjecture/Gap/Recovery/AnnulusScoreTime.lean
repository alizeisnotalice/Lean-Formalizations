module

public import Gap.Recovery.AnnulusScore
public import Gap.Recovery.AnnulusTimeActual
public import Gap.Moving.JointHeatKernel

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct Metric
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

/-- Exact product bound after integrating the two factors of the pointwise
projected score against the same time measure. -/
theorem projected_score_integral_sq {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : Measure X) {s : X → G} {d q : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : Integrable d μ) (hq : Integrable q μ)
    (hd₀ : 0 ≤ᵐ[μ] d) (hq₀ : 0 ≤ᵐ[μ] q)
    (hS : ∀ᵐ x ∂μ, ‖s x‖^2 ≤ C^2*d x*q x) :
    ‖∫ x,s x ∂μ‖^2 ≤ C^2*(∫ x,d x ∂μ)*(∫ x,q x ∂μ) := by
  let f := fun x => Real.sqrt (d x)
  let g := fun x => Real.sqrt (q x)
  have hfEq : (fun x => f x^2) =ᵐ[μ] d := hd₀.mono fun _ h => Real.sq_sqrt h
  have hgEq : (fun x => g x^2) =ᵐ[μ] q := hq₀.mono fun _ h => Real.sq_sqrt h
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hd.aestronglyMeasurable)).2 (hd.congr hfEq.symm)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable)).2 (hq.congr hgEq.symm)
  have hI : Integrable (fun x => |f x| *|g x|) μ := by
    simpa only [Pi.mul_def,Real.norm_eq_abs] using (memLp_one_iff_integrable.mp (hf.norm.mul hg.norm))
  have hP : ∀ᵐ x ∂μ, ‖s x‖ ≤ C*(|f x| *|g x|) := by
    filter_upwards [hS,hfEq,hgEq] with x hx hd' hq'
    apply le_of_sq_le_sq _ (mul_nonneg hC (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [mul_pow,mul_pow,sq_abs,sq_abs,hd',hq']
    simpa only [mul_assoc] using hx
  have hNorm := (norm_integral_le_integral_norm (μ := μ) s).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI.const_mul C) hP)
  rw [integral_const_mul] at hNorm
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hf hg
  rw [integral_congr_ae hfEq,integral_congr_ae hgEq] at hCS
  have H := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans (mul_le_mul_of_nonneg_left hCS hC)) 2
  simpa only [mul_pow,Real.sq_sqrt (integral_nonneg_of_ae hd₀),
    Real.sq_sqrt (integral_nonneg_of_ae hq₀),mul_assoc] using H

variable {n : ℕ}

theorem annulus_normalScore_integrable_time (hn : 0 < n) {ρ e : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (he : ContDiff ℝ ∞ e) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    IntervalIntegrable (fun t => ∫ y, normalScoreEnergy n A x t y * e y^2 ∂weighted ρ) volume a b := by
  let D := fun t => heatApply (kernel n) t (fun y => ρ y*e y^2) x
  let F := fun y => ρ y*e y^2
  let R := divS (chargeCurrent ρ A (fun y => e y^2))
  let N := fun t => ∫ y, normalScoreEnergy n A x t y * e y^2 ∂weighted ρ
  let S := fun t => heatApply (kernel n) t (lapS F) x + D t/(2*t) - heatApply (kernel n) t R x
  have hF : ContDiff ℝ ∞ F := h.1.mul (he.pow 2)
  have hR : ContDiff ℝ ∞ R := contDiff_divS (chargeCurrent_smooth h (he.pow 2))
  have h0 : Icc a b ⊆ Ici (0:ℝ) := fun _ ht => ha.le.trans ht.1
  have hD0 : ContinuousOn D (Icc a b) := (roundHeat_fixed_point_continuousOn hn hF hx).mono h0
  have hD1 : ContinuousOn (fun t => D t/(2*t)) (Icc a b) :=
    hD0.div ((continuous_const.mul continuous_id).continuousOn)
      (fun t ht => mul_ne_zero two_ne_zero (ha.trans_le ht.1).ne')
  have hD2 := (roundHeat_fixed_point_continuousOn hn (Geometry.contDiff_lapS hF) hx).mono h0
  have hD3 := (roundHeat_fixed_point_continuousOn hn hR hx).mono h0
  have hSc : ContinuousOn S (Icc a b) := (hD2.add hD1).sub hD3
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply ((hSc.intervalIntegrable_of_Icc hab).1).mono'
    (measurable_weighted_annulusNormalScore hn h he.continuous x ha)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : 0 < t := ha.trans ht.1
  have hN₀ : 0 ≤ N t := integral_nonneg_of_ae <|
    (h.2.2.1.2.1.and h.2.2.1.2.2.2.1).mono fun y hy =>
      mul_nonneg (div_nonneg (complement_pos hn hy.1 hy.2 _)
        (kernel_positive hn ht' hx hy.1).le) (sq_nonneg _)
  rw [show ‖N t‖ = N t from Real.norm_of_nonneg hN₀]
  have hi := annulus_weighted_normalScore_le hn h he ht' hx
  have hEq : (fun r => stressHeatApply (weighted ρ) (fun y => e y^2) r x) =ᶠ[𝓝 t] D :=
    (show ∀ᶠ r : ℝ in 𝓝 t, r ∈ Ioi 0 from Ioi_mem_nhds ht').mono
      fun _ hr => stressHeatApply_eq_round_heatApply_weight hn h (fun y => e y^2) hr x
  rw [hEq.deriv_eq, (roundHeat_derivative_source hn ht' hx hF).deriv, hEq.eq_of_nhds] at hi
  exact hi

/-- The projected score part of the annulus derivative, with the
physical conditional bivector angle and the physical (e^2) score. -/
theorem actual_annulus_projected_score_integral (hn : 0 < n) {ρ V e p : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (he : ContDiff ℝ ∞ e) (hp : Continuous p) {l C : ℝ} (hl : 0 < l) (hC : 0 ≤ C)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {η : Amb n ⊗[ℝ] Amb n} (hη : ‖η‖ = 1)
    (hVpos : ∀ᵐ y ∂weighted ρ, 0 ≤ V y)
    (hpBound : ∀ᵐ y ∂weighted ρ, p y ^ 2 ≤ C^2 * e y ^ 2 * V y) :
    ‖∫ t in l/2..l, lineComplement η (normalScoreVector n (weighted ρ) A p t x)‖^2 ≤
      C^2*(∫ t in l/2..l,annulusAngleDensity (weighted ρ) A V η t x)*
        (∫ t in l/2..l,∫ y, normalScoreEnergy n A x t y * e y^2 ∂weighted ρ) := by
  let d := fun t => annulusAngleDensity (weighted ρ) A V η t x
  let q := fun t => ∫ y, normalScoreEnergy n A x t y * e y^2 ∂weighted ρ
  let μ := volume.restrict (Ioc (l/2) l)
  have ha : 0 < l/2 := half_pos hl
  have hab : l/2 ≤ l := by linarith
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hq : Integrable q μ := (annulus_normalScore_integrable_time hn h he ha hab hx).1
  have hd₀ (t : ℝ) (ht : 0 < t) : 0 ≤ d t := by
    apply integral_nonneg_of_ae
    filter_upwards [hVpos,h.2.2.1.2.1] with y hVy hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ht hx hy).le hVy)
      (projectedLineGap_and_normal_CS hn h hy hη 0).1
  have hq₀ (t : ℝ) (ht : 0 < t) : 0 ≤ q t := integral_nonneg_of_ae <|
    (h.2.2.1.2.1.and h.2.2.1.2.2.2.1).mono fun y hy =>
      mul_nonneg (div_nonneg (complement_pos hn hy.1 hy.2 _)
        (kernel_positive hn ht hx hy.1).le) (sq_nonneg _)
  let c := fun t : ℝ => max (l/2) (min l t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let G := fun z : ℝ × Amb n => kernel n (c z.1) x z.2 * V z.2 * projectedLineGap n A η z.2
  have hKG : Continuous (fun z : ℝ × Amb n => kernel n (c z.1) x z.2) :=
    continuousOn_univ.mp <| (kernel_joint_smooth hn).continuousOn.comp
      ((((hc.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd).continuousOn)
      (fun z _ => ⟨⟨ha.trans_le (le_max_left _ _),mem_univ _⟩,mem_univ _⟩)
  have hG : Continuous G :=
    ((hKG.mul (hV.comp continuous_snd)).mul
      ((continuous_projectedLineGap h.2.1.continuous η).comp continuous_snd))
  have hpC : Smoothing.CompactParam (weighted ρ) (fun y => y) :=
    ⟨aestronglyMeasurable_id,sphere (0 : Amb n) (Real.sqrt n),isCompact_sphere _ _,
      h.2.2.1.2.1.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy⟩
  have hCont : Continuous (fun t => ∫ y, G (t,y) ∂weighted ρ) := hpC.continuous_integral hG
  have hi : Integrable d μ := by
    apply (hCont.intervalIntegrable (l/2) l).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [G,c,min_eq_right ht.2,max_eq_right ht.1.le,annulusAngleDensity,d]
  simp only [intervalIntegral.integral_of_le hab]
  apply projected_score_integral_sq μ hC hi hq
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hd₀ t (ha.trans ht.1))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hq₀ t (ha.trans ht.1))
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
    annulus_projected_score hn h (ha.trans ht.1) hx hV he.continuous hp hη hVpos hpBound

end YauGap.Recovery
