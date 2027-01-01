module
public import Gap.Recovery.Section10.ActualPhaseP32ChiBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint
open scoped ENNReal

theorem phase_signed_lintegral_abs {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℝ):
    ENNReal.ofReal |∫x,g x∂μ|≤∫⁻x,ENNReal.ofReal |g x|∂μ:=by
  simpa only [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm (μ:=μ) g

theorem phase_signed_row_bracket {ι:Type*}(I:Finset ι)(m:ι→ℝ)(hm:∀i,0≤m i)(T:ℝ)(g:ι→ℝ→ℝ):
    ENNReal.ofReal |∑i∈I,m i*(∫t,g i t∂logTime T)|≤
      recoveryBracket I (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal |g i t|):=by
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]
  unfold recoveryBracket
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (hm i),ENNReal.ofReal_mul (hm i)]
  exact mul_le_mul' le_rfl (phase_signed_lintegral_abs _ _)
end YauGap.Recovery
