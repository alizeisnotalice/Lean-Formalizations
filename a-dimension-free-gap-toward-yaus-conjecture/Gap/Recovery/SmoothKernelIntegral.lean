module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

omit [NormedSpace ℝ Y] in
theorem integrable_smul_of_continuousOn_compact_support
    [SecondCountableTopology Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Y} {S : Set Y} (hS : IsCompact S) (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    {F : Y → E} (hF : ContinuousOn F S) {g : Y → ℝ} (hg : Integrable g μ) :
    Integrable (fun y => g y • F y) μ := by
  have hFMeas := hF.aestronglyMeasurable hS.measurableSet (μ := μ)
  rw [Measure.restrict_eq_self_of_ae_mem hSupport] at hFMeas
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hF
  apply (hg.norm.mul_const B).mono' (hg.aestronglyMeasurable.smul hFMeas)
  filter_upwards [hSupport] with y hy
  change ‖g y • F y‖ ≤ ‖g y‖ * B
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)

/-- Smooth parameter integration over a finite measure supported on an
actual compact set. The parameter domain can be any open set. -/
theorem contDiffOn_integral_compact_support (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Set Y} (hS : IsCompact S) (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    {U : Set X} (hU : IsOpen U) {F : X → Y → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, F x y ∂μ) U := by
  have h := ContDiffOn.parametric_integral (μ := μ) hU hS (s₀ := S) (subset_refl S)
    hF (measure_ne_top μ S)
  rwa [Measure.restrict_eq_self_of_ae_mem hSupport] at h

/-- C∞ parameter integration against an arbitrary integrable signed
weight on a compact law. Both positive densities are finite measures
on exactly the same compact set. -/
theorem contDiffOn_weighted_integral_compact_support (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Set Y} (hS : IsCompact S) (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    {U : Set X} (hU : IsOpen U) {F : X → Y → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ S))
    {g : Y → ℝ} (hg : Integrable g μ) (hgMeas : Measurable g) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, F x y * g y ∂μ) U := by
  let μp := μ.withDensity (fun y => ENNReal.ofReal (g y))
  let μm := μ.withDensity (fun y => ENNReal.ofReal (-g y))
  let : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hg.2
  let : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hpS : ∀ᵐ x ∂μp, x ∈ S := (withDensity_absolutelyContinuous _ _).ae_le hSupport
  have hmS : ∀ᵐ x ∂μm, x ∈ S := (withDensity_absolutelyContinuous _ _).ae_le hSupport
  apply ((contDiffOn_integral_compact_support μp hS hpS hU hF).sub
    (contDiffOn_integral_compact_support μm hS hmS hU hF)).congr
  intro x hx
  change (∫ y, F x y * g y ∂μ) = (∫ y, F x y ∂μp) - (∫ y, F x y ∂μm)
  have hContinuous : ContinuousOn (F x) S := by
    exact hF.continuousOn.uncurry_left x hx
  have hContinuousMeas := hContinuous.aestronglyMeasurable hS.measurableSet (μ := μ)
  rw [Measure.restrict_eq_self_of_ae_mem hSupport] at hContinuousMeas
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hContinuous
  have hInt (w : Y → ℝ) (hw : Integrable w μ) :
      Integrable (fun y => w y * F x y) μ := by
    apply (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul hContinuousMeas)
    exact hSupport.mono fun y hy => by
      change ‖w y * F x y‖ ≤ ‖w y‖ * C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)
  have hgPos : Integrable (fun y => (ENNReal.ofReal (g y)).toReal) μ := by
    simpa only [ENNReal.toReal_ofReal'] using hg.pos_part
  have hgNeg : Integrable (fun y => (ENNReal.ofReal (-g y)).toReal) μ := by
    simpa only [ENNReal.toReal_ofReal', Pi.neg_apply] using hg.neg.pos_part
  unfold μp μm
  have hMeasNeg : Measurable (fun y => ENNReal.ofReal (-g y)) := hgMeas.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hgMeas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (F x),
      integral_withDensity_eq_integral_toReal_smul hMeasNeg
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (F x)]
  simp only [smul_eq_mul]
  rw [← integral_sub (hInt _ hgPos) (hInt _ hgNeg)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  by_cases h : 0 ≤ g y
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_comm]
  · have h' := le_of_not_ge h
    simp [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), mul_comm]

/-- The Fréchet derivative of the weighted parametric integral, with the
same compact-support assumptions. It applies again to the first
derivative kernel to obtain higher spatial derivatives. -/
theorem hasFDerivAt_weighted_integral_compact_support
    [ProperSpace X] [SecondCountableTopology Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Set Y} (hS : IsCompact S) (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    {U : Set X} (hU : IsOpen U) {F : X → Y → E}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ S))
    {g : Y → ℝ} (hg : Integrable g μ) {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun x' => ∫ y, g y • F x' y ∂μ)
      (∫ y, g y • fderiv ℝ (fun x' => F x' y) x ∂μ) x := by
  let D : X → Y → X →L[ℝ] E := fun r y => fderiv ℝ (fun r' => F r' y) r
  have hD : ContinuousOn (Function.uncurry D) (U ×ˢ S) := by
    exact (hF.fderiv_left (n := 0) hU).continuousOn
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx)
  let T := closedBall x (ε / 2)
  let N := ball x (ε / 2)
  have hNT : N ⊆ T := ball_subset_closedBall
  have hTU : T ⊆ U := (closedBall_subset_ball (by linarith)).trans hUε
  have hN : N ∈ 𝓝 x := ball_mem_nhds x (half_pos hε)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (ε / 2)).prod hS).exists_bound_of_continuousOn
    (hD.mono (prod_mono_left hTU))
  have hMeas (r : X) (hr : r ∈ U) : AEStronglyMeasurable (F r) μ := by
    have h := (hF.continuousOn.uncurry_left r hr).aestronglyMeasurable hS.measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hSupport] at h
  have hDMeas : AEStronglyMeasurable (D x) μ := by
    have h := (hD.uncurry_left x hx).aestronglyMeasurable hS.measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hSupport] at h
  have hFInt : Integrable (fun y => g y • F x y) μ := by
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hF.continuousOn.uncurry_left x hx)
    apply (hg.norm.mul_const B).mono' (hg.aestronglyMeasurable.smul (hMeas x hx))
    filter_upwards [hSupport] with y hy
    change ‖g y • F x y‖ ≤ ‖g y‖ * B
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB y hy) (norm_nonneg _)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := N) (bound := fun y => ‖g y‖ * C) hN
  · exact (show ∀ᶠ r in 𝓝 x, r ∈ N from hN).mono fun r hr =>
      hg.aestronglyMeasurable.smul (hMeas r (hTU (hNT hr)))
  · exact hFInt
  · exact hg.aestronglyMeasurable.smul hDMeas
  · filter_upwards [hSupport] with y hy r hr
    change ‖g y • D r y‖ ≤ ‖g y‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (r,y) ⟨hNT hr, hy⟩) (norm_nonneg _)
  · exact hg.norm.mul_const C
  · filter_upwards [hSupport] with y hy r hr
    have hrU := hTU (hNT hr)
    have hF' : ContDiffOn ℝ 1 (fun r' => F r' y) U :=
      hF.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
        (show MapsTo (fun r' => (r', y)) U (U ×ˢ S) from fun r' hr' => ⟨hr', hy⟩)
    exact ((hF'.differentiableOn_one r hrU).differentiableAt
      (hU.mem_nhds hrU)).hasFDerivAt.const_smul (g y)

end YauGap.Recovery
