module

public import Gap.Recovery.RecoveryDetectorCostMeasurable

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- The physical fractions are averaged after the whole positive
marker bracket. This immediately preserves each uniform dyadic cost. -/
theorem detectorLaw_fraction_lintegral (h : ℝ) {F : DetectorSample ι → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂L.detectorLaw h) =
      ∫⁻ r,recoveryBracket L.indices L.weight L.T (fun i t => F (i,t,r,())) ∂recoveryAverageLaw h := by
  rw [L.detectorLaw_lintegral h hF]
  apply recoveryBracket_fraction_fubini
  intro i hi
  exact hF.comp (measurable_const.prodMk
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

theorem detectorLaw_fixed_cost (h : ℝ) (hh : 0 < h) {F : DetectorSample ι → ℝ≥0∞}
    (hF : Measurable F) (hEq : ∀ i t r, F (i,t,r,()) = F (i,t,0,())) :
    (∫⁻ p,F p ∂L.detectorLaw h) =
      recoveryBracket L.indices L.weight L.T (fun i t => F (i,t,0,())) := by
  let _ : IsProbabilityMeasure (recoveryAverageLaw h) := recoveryAverageLaw_probability hh
  rw [L.detectorLaw_fraction_lintegral h hF]
  simp only [hEq,lintegral_const,IsProbabilityMeasure.measure_univ,mul_one]

theorem detectorLaw_remainder_cost_le (hn : 0 < n) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) {g : ι → ℝ → Amb n → ℝ}
    (hG : ∀ i,Measurable (Function.uncurry (g i))) (hg : ∀ i t,ContDiff ℝ ∞ (g i t))
    {h C e : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hCost : ∀ r ∈ Ioc h (2*h),
      recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (L.detectorRemainder hn A g (i,t,r,()))) ≤
        ENNReal.ofReal (C*r^(49/100 : ℝ)+e)) :
    (∫⁻ p,ENNReal.ofReal (L.detectorRemainder hn A g p) ∂L.detectorLaw h) ≤
      ENNReal.ofReal (C*(2*h)^(49/100 : ℝ)+e) := by
  let _ : IsProbabilityMeasure (recoveryAverageLaw h) := recoveryAverageLaw_probability hh
  have hSupport : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  rw [L.detectorLaw_fraction_lintegral h (L.detectorRemainder_measurable hn hPair hG hg).ennreal_ofReal]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (C*(2*h)^(49/100 : ℝ)+e)) ?_).trans_eq ?_
  · filter_upwards [hSupport] with r hr
    have hr₀ := hh.trans hr.1
    refine (hCost r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr₀.le hr.2 (show (0:ℝ) ≤ 49/100 by norm_num)) hC) e
  · rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := recoveryAverageLaw h),mul_one]

end RecoveryGradientList

end YauGap.Recovery
