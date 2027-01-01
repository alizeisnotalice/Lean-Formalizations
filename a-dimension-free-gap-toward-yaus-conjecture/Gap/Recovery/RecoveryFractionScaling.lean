module

public import Gap.Recovery.RecoveryObservationBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

/-- Positive scale change of the normalized fraction law. -/
theorem recoveryAverageLaw_map_mul {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    Measure.map (fun r => u*r) (recoveryAverageLaw h) = recoveryAverageLaw (u*h) := by
  ext S hS
  have hmeas : Measurable (fun r : ℝ => u*r) := measurable_const.mul measurable_id
  have hP : (fun r => u*r) ⁻¹' S ∩ Ioc h (2*h) = (fun r => u*r) ⁻¹' (S ∩ Ioc (u*h) (2*(u*h))) := by
    ext r
    simp only [mem_inter_iff,mem_preimage,mem_Ioc]
    rw [show 2*(u*h)=u*(2*h) by ring,mul_lt_mul_iff_right₀ hu,mul_le_mul_iff_right₀ hu]
  rw [Measure.map_apply hmeas hS,recoveryAverageLaw,recoveryAverageLaw,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.restrict_apply (hS.preimage hmeas),Measure.restrict_apply hS,
    hP, Real.volume_preimage_mul_left hu.ne',abs_of_nonneg (inv_nonneg.mpr hu.le),
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), mul_inv_rev]

theorem recoveryAverageLaw_lintegral_mul {h u : ℝ} (hh : 0 < h) (hu : 0 < u)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r,F (u*r) ∂recoveryAverageLaw h) = ∫⁻ r,F r ∂recoveryAverageLaw (u*h) := by
  have hm : Measurable (fun r : ℝ => u*r) := measurable_const.mul measurable_id
  rw [← recoveryAverageLaw_map_mul hh hu, lintegral_map hF hm]

theorem RecoveryGradientList.gradient_measurable {n : ℕ} {ι : Type*}
    (L : RecoveryGradientList n ι) (η : ℝ) : Measurable (L.gradient η) := by
  unfold RecoveryGradientList.gradient recoveryBracket
  let _ : SigmaFinite (logTime L.T) := by unfold logTime; infer_instance
  exact Finset.measurable_sum _ fun i _ => (L.gradientRow_measurable η i).lintegral_prod_left'.const_mul _

theorem RecoveryGradientList.observationLaw_gradientTail_scaled {n : ℕ} {ι : Type*}
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (L : RecoveryGradientList n ι) (hn : 0 < n) {h u : ℝ} (hh : 0 < h) (hu : 0 < u) (η : ℝ) :
    L.observationLaw h u {p | η < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖} =
      ∫⁻ r,L.gradient η r ∂recoveryAverageLaw (u*h) :=
  (L.observationLaw_gradientTail hn hh hu η).trans (recoveryAverageLaw_lintegral_mul hh hu (L.gradient_measurable η))

end YauGap.Recovery
