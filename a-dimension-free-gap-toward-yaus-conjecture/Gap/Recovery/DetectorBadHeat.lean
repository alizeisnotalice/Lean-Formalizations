module

public import Gap.Recovery.DetectorLoss
public import Gap.Angular.RotationScalarHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- The detector's discarded mass on the actual rotation law is exactly
its scalar round heat probability. The initial support condition is
used only to identify the orbit law and the spherical predicate. -/
theorem detector_bad_mass_eq_scalar_heat (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (μ : Measure (Amb n)) [SFinite μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {a : ℝ} {Y : Amb n → Amb n} (hY : Measurable Y)
    {ψ : Amb n → ℝ} (hψ : Measurable ψ) :
    let bad := {x : Amb n | ψ x ≠ 1 ∨ a < ‖Y x‖}
    (μ.prod (tensorHeatLaw n hn (Real.toNNReal t))) (detectorGood a Y ψ)ᶜ =
      ∫⁻ y, ∫⁻ x in bad, ENNReal.ofReal (kernel n t y x) ∂round n ∂μ := by
  let bad := {x : Amb n | ψ x ≠ 1 ∨ a < ‖Y x‖}
  let L := roundRotationHeatLaw n hn
  let ν := tensorHeatLaw n hn (Real.toNNReal t)
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn _
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hBad : MeasurableSet bad :=
    (measurableSet_eq_fun hψ measurable_const).compl.union
      (measurableSet_lt measurable_const hY.norm)
  have hGood := measurableSet_detectorGood a hY hψ
  change (μ.prod ν) (detectorGood a Y ψ)ᶜ = _
  rw [Measure.prod_apply hGood.compl]
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  let φ : TensorRotationGroup n → Amb n := fun j => (Unitary.linearIsometryEquiv j).symm y
  have hForward : Measurable (fun j : TensorRotationGroup n => L.rotation j y) :=
    L.measurable_rotate y
  have hBackward : φ = (fun j => L.rotation j y) ∘ Inv.inv := by
    funext j
    rfl
  have hInv : Measurable (Inv.inv : TensorRotationGroup n → TensorRotationGroup n) := by
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
  have hφ : Measurable φ := hBackward.symm ▸ hForward.comp hInv
  have hLaw : ν.map φ = kernelMeasure n t y := by
    rw [hBackward,← Measure.map_map hForward hInv]
    have he : ν.map Inv.inv = ν := roundRotationHeatLaw_map_inv hn t
    rw [he]
    exact roundRotationHeat_pushforward hn ht hy
  have hSet : Prod.mk y ⁻¹' (detectorGood a Y ψ)ᶜ = φ ⁻¹' bad := by
    ext j
    change ¬ (‖y‖ = Real.sqrt (n : ℝ) ∧ ψ (φ j) = 1 ∧ ‖Y (φ j)‖ ≤ a) ↔
      ψ (φ j) ≠ 1 ∨ a < ‖Y (φ j)‖
    by_cases h : ψ (φ j) = 1 <;> simp [hy,h,not_le]
  rw [hSet, ← Measure.map_apply hφ hBad, hLaw, kernelMeasure, withDensity_apply _ hBad]

end YauGap.Recovery
