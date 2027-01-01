module

public import Gap.Selection.FirstVariationSource
public import Gap.Selection.FirstVariationScore
public import Gap.Selection.FisherBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {σ : Measure (Amb n)} {A : Amb n → End n} {F : Amb n → Amb n}

theorem finite_weightedKernel_integral_mass [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} (hw : Integrable w σ) :
    Integrable (weightedHeatDensity (kernel n) σ w t) (round n) ∧
      (∫ x, weightedHeatDensity (kernel n) σ w t x ∂round n) = ∫ y, w y ∂σ := by
  let H (p : Amb n × Amb n) := kernel n t p.1 p.2 * w p.2
  let μ := (round n).prod σ
  let p := (Smoothing.round_param n).prod (finite_round_param hσ)
  obtain ⟨_,S,hS,hSupp⟩ := p
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (kernel_smooth hn ht).continuous.continuousOn
  have hi : Integrable H μ := by
    refine ((hw.norm.comp_snd (round n)).const_mul M).mono'
      ((kernel_smooth hn ht).continuous.aestronglyMeasurable.mul (hw.1.comp_snd)) ?_
    filter_upwards [hSupp] with q hq
    change ‖kernel n t q.1 q.2 * w q.2‖ ≤ M * ‖w q.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ hq) (norm_nonneg _)
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ x, ∫ y,H (x,y) ∂σ ∂round n) = ∫ y,w y ∂σ
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hσ] with y hy
  change (∫ x,kernel n t x y*w y ∂round n) = _
  rw [integral_mul_const,show (∫ x, kernel n t x y ∂round n) =
      ∫ x, kernel n t y x ∂round n from integral_congr_ae (ae_of_all _ fun x => kernel_symm t x y),
    kernel_mass hn ht hy,one_mul]

theorem firstVariationError_energy_budget (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) (hMass : 0 < σ.real univ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => ‖firstVariationError σ F t x‖^2 / firstVariationDensity σ t x)
      (round n) ∧ (∫ x, ‖firstVariationError σ F t x‖^2 / firstVariationDensity σ t x ∂round n)
        ≤ ∫ y, ‖F y‖^2 ∂σ := by
  letI : IsFiniteMeasure σ := hσ.1
  have hF := firstVariation_F_integrable hσ
  have hF₂ := firstVariation_F_norm_sq_integrable hσ
  let e := firstVariationError σ F t
  let p := firstVariationDensity σ t
  let T := weightedHeatDensity (kernel n) σ (fun y => ‖F y‖^2) t
  obtain ⟨hI,hT⟩ := finite_weightedKernel_integral_mass hn hσ.2.1 ht hF₂
  have hP : AEStronglyMeasurable p (round n) := (firstVariationDensity_smooth hn hσ.2.1 ht).continuous.aestronglyMeasurable
  have hE := (firstVariationError_aeStronglyMeasurable hn hF.1 ht).norm.pow 2
  have hMeas : AEStronglyMeasurable (fun x => ‖e x‖^2 / p x) (round n) := by
    change AEStronglyMeasurable (fun x => ‖e x‖^2 * (p x)⁻¹) (round n)
    exact hE.mul (measurable_inv.comp_aemeasurable hP.aemeasurable).aestronglyMeasurable
  have hAE : ∀ᵐ x ∂round n, 0 ≤ ‖e x‖^2 / p x ∧ ‖e x‖^2 / p x ≤ T x := by
    filter_upwards [round_support n] with x hx
    exact ⟨div_nonneg (sq_nonneg _) (firstVariationDensity_positive hn hσ.2.1 hMass ht hx).le,
      firstVariationError_square_le hn hσ.2.1 hMass hF hF₂ ht hx⟩
  have hEInt := hI.mono' hMeas (hAE.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  refine ⟨hEInt,?_⟩
  exact (integral_mono_ae hEInt hI (hAE.mono fun x hx => hx.2)).trans_eq hT

/-- Proposition 3.2's finite-mass first-variation flow data, including
the full coefficient of the Fisher term in the pointwise inequality. -/
theorem firstVariationDensity_replacementBounds (budget : ℝ) (hK : 0 ≤ budget) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (σ : Measure (Amb n)) (A : Amb n → End n)
      (F : Amb n → Amb n), HasFirstVariationStress σ A F budget → 0 < σ.real univ →
      Replacement.Bounds (firstVariationDensity σ) K := by
  refine ⟨7*budget,by positivity,?_⟩
  intro n hn σ A F hσ hMass
  have hn₀ : 0 < n := by omega
  letI : IsFiniteMeasure σ := hσ.1
  let p := firstVariationDensity σ
  have hp (t : ℝ) (ht : 0 < t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 < p t x :=
    firstVariationDensity_positive hn₀ hσ.2.1 hMass ht hx
  refine ⟨by positivity,fun t ht => firstVariationDensity_smooth hn₀ hσ.2.1 ht,hp,
    firstVariationDensity_joint hn₀ hσ.2.1,firstVariationDensity_lap_joint hn₀ hσ.2.1,
    fun t ht x hx => firstVariationDensity_heat hn₀ hσ.2.1 ht hx,
    ?_,?_,?_⟩
  · intro t ht
    rw [firstVariationDensity_mass hn₀ hσ.2.1 ht,firstVariationDensity_mass hn₀ hσ.2.1 zero_lt_one]
  · rw [firstVariationDensity_mass hn₀ hσ.2.1 zero_lt_one]
    linarith only [hσ.2.2.2.2.2.2.1,integral_nonneg (μ := σ) (fun y => sq_nonneg ‖F y‖),hK]
  · intro t ht ht₁
    let d := gradS (p t)
    let e := firstVariationError σ F t
    let g := firstVariationSource σ F t
    let D := fun x => ‖d x‖^2 / p t x
    let Q := fun x => ‖d x-e x‖^2 / p t x
    let E := fun x => ‖e x‖^2 / p t x
    let M := fun x => 2*‖d x‖*‖e x‖ / p t x
    let V := fun x => |g x| + M x
    let S := sphere (0 : Amb n) (Real.sqrt n)
    have hS : ∀ᵐ x ∂round n, x ∈ S :=
      (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
    have hp₀ : ∀ᵐ x ∂round n, 0 < p t x := (round_support n).mono fun x hx => hp t ht x hx
    have hP := firstVariationDensity_smooth hn₀ hσ.2.1 ht
    have hDCont : Continuous d := (Geometry.contDiff_gradS hP).continuous
    have hDInt : Integrable D (round n) := by
      have hCont : ContinuousOn D S :=
        (hDCont.norm.pow 2).continuousOn.div hP.continuous.continuousOn
          (fun x hx => (hp t ht x (mem_sphere_zero_iff_norm.mp hx)).ne')
      have hi := hCont.integrableOn_compact (μ := round n) (isCompact_sphere _ _)
      rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] at hi
    have hR := isotropic_round_stress hn₀
    have hLap := hR.integrable (Geometry.contDiff_lapS hP).continuous
    have hPI := hR.integrable hP.continuous
    have hg := firstVariationSource_smooth hn₀ hσ.2.1
      (have := firstVariation_F_integrable hσ; this) ht
    have hgI : Integrable g (round n) := hR.integrable hg.continuous
    obtain ⟨hEI,hE₀⟩ := firstVariationError_energy_budget hn₀ hσ hMass ht
    have hE₁ : (∫ x, E x ∂round n) ≤ budget := by
      exact hE₀.trans (by linarith only [hσ.2.2.2.2.2.2.1, measureReal_nonneg (μ := σ) (s := univ)])
    have hPoint : ∀ᵐ x ∂round n, Q x - p t x/(2*t) - g x ≤ lapS (p t) x := by
      filter_upwards [round_support n] with x hx
      have hQ := firstVariation_correctedGradient_square_le hn₀ hσ hMass ht hx
      have hG := firstVariation_heat_density_lower hn₀ hσ ht hx
      have hL := (finite_actual_heat_density_hasDerivAt hn₀ hσ.2.1 hx ht).unique
        (firstVariationDensity_heat hn₀ hσ.2.1 ht hx)
      change Q x ≤ ∫ y, complementaryHeatScore A t x y ∂σ at hQ
      change (∫ y, complementaryHeatScore A t x y ∂σ) - p t x/(2*t) - g x ≤
        ∫ y, lapS (kernel n t x) y ∂σ at hG
      rw [hL] at hG
      linarith only [hG,hQ]
    have heI := firstVariationError_aeStronglyMeasurable hn₀
      (firstVariation_F_integrable hσ).aestronglyMeasurable ht
    have hInv : AEStronglyMeasurable (fun x => (p t x)⁻¹) (round n) :=
      (measurable_inv.comp hP.continuous.measurable).aestronglyMeasurable
    have hQm : AEStronglyMeasurable Q (round n) :=
      ((hDCont.aestronglyMeasurable.sub heI).norm.pow 2).mul hInv
    have hQInt : Integrable Q (round n) := by
      refine ((hLap.add (hPI.div_const (2*t))).add hgI).mono' hQm ?_
      filter_upwards [hPoint,hp₀] with x hx hpx
      change ‖Q x‖ ≤ lapS (p t) x + p t x/(2*t) + g x
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpx.le)]
      linarith only [hx]
    have hMm : AEStronglyMeasurable M (round n) := by
      change AEStronglyMeasurable (fun x => 2*‖d x‖*‖e x‖*(p t x)⁻¹) (round n)
      exact ((((hDCont.norm.const_mul 2).aestronglyMeasurable).mul heI.norm).mul hInv)
    have hMI : Integrable M (round n) := by
      refine (hDInt.add hEI).mono' hMm ?_
      filter_upwards [hp₀] with x hx
      change ‖M x‖ ≤ D x+E x
      rw [Real.norm_of_nonneg (by unfold M; positivity)]
      simpa only [one_mul,div_one] using fisher_error_young hx zero_lt_one (d x) (e x)
    have hM₁ : (∫ x, p t x ∂round n) ≤ budget := by
      rw [firstVariationDensity_mass hn₀ hσ.2.1 ht]
      linarith only [hσ.2.2.2.2.2.2.1,integral_nonneg (μ := σ) (fun y => sq_nonneg ‖F y‖)]
    obtain ⟨hF₁,hF₂,hF₃⟩ := fisher_firstVariation_budget (round n) (p t)
      (lapS (p t)) g d e ht ht₁ hK hp₀ hPI hLap hgI hQInt hDInt hEI hMI hM₁
      (integral_round_lapS_zero hn₀ hP) (firstVariationSource_L1_bound hn₀ hK hσ ht) hE₁ hPoint
    refine ⟨hF₁.trans (div_le_div_of_nonneg_right (by linarith only [hK]) ht.le),
      V,hgI.abs.add hMI,hp₀.mono (fun x hx => by unfold V M; positivity),hF₂,hF₃⟩

end YauGap.Selection
