module

public import Gap.Moving.ActualEndpointPairBudget
public import Gap.Moving.AuxiliaryBandHeat

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat

/-- The real truncated tangential source is bounded by the full positive
endpoint heat budget of its finite measure. -/
theorem endpoint_source_majorant {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {E : Amb n → ℝ}
    (hEi : Integrable E (weighted ρ)) (hE₀ : 0 ≤ᵐ[weighted ρ] E)
    {t L : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let ν := τ.withDensity fun y => ENNReal.ofReal (E y)
    ENNReal.ofReal (∫ l in Ioc t L, movingHeatTimeDensity t l*l*stressHeatApply τ E l x) ≤
      ∫⁻ l in Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l*l)*
        (∫⁻ y, positiveKernel n (l,x,y) ∂ν) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let ν := τ.withDensity fun y => ENNReal.ofReal (E y)
  let F := fun l => movingHeatTimeDensity t l*l*stressHeatApply τ E l x
  let J := Ioc t L
  have hνMass : ν univ = ENNReal.ofReal (∫ y, E y ∂τ) := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hEi hE₀]
  let : IsFiniteMeasure ν := ⟨by rw [hνMass]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  change ENNReal.ofReal (∫ l in J, F l) ≤ _
  have hWC : ContinuousOn (movingHeatTimeDensity t) (Icc t L) :=
    continuousOn_const.div (continuous_id.pow 97).continuousOn fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne'
  have hHC : ContinuousOn (fun l => stressHeatApply τ E l x) (Icc t L) := fun l hl =>
    (heat_integral_hasDerivAt hn (ht.trans_le hl.1) hx pair.2.2.1.2.1 hEi).continuousAt.continuousWithinAt
  have hFi : IntegrableOn F J :=
    (((hWC.mul continuousOn_id).mul hHC).integrableOn_compact (μ := volume) isCompact_Icc)
      |>.mono_set Ioc_subset_Icc_self
  have hF₀ : 0 ≤ᵐ[volume.restrict J] F :=
    (ae_restrict_mem measurableSet_Ioc).mono fun l hl => by
      have hl₀ := ht.trans hl.1
      exact mul_nonneg (by unfold movingHeatTimeDensity; positivity)
        (stressHeatApply_nonneg hn hl₀ hx pair.2.2.1.2.1 hE₀)
  rw [ofReal_integral_eq_lintegral_ofReal hFi hF₀]
  have heq : (∫⁻ l in J, ENNReal.ofReal (F l)) =
      ∫⁻ l in J, ENNReal.ofReal (movingHeatTimeDensity t l*l)*
        (∫⁻ y, positiveKernel n (l,x,y) ∂ν) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with l hl
    have hl₀ := ht.trans hl.1
    rw [lintegral_positiveKernel_eq hn hν hl₀ hx,
      measureHeat_withDensity_real hEi.aestronglyMeasurable.aemeasurable hE₀,
      ← ENNReal.ofReal_mul (by unfold movingHeatTimeDensity; positivity)]
  rw [heq]
  exact lintegral_mono_set (fun _ hl => hl.1)

end YauGap.Moving
