module
public import R543.ActualPositiveFrequency
public import R545.ActualCompactFourierLipschitz
public import R543.ActualGroupedAffine

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

def sharpFreqNorm (m:ℕ):Measure (EVec m):=
  (freqMass m 2)⁻¹•freqBall m 1

def sharpFreqBase (m:ℕ):Measure (EVec m):=
  ((freqMass m 2)⁻¹)^2•rawDifference m 1

theorem sharpFreqNorm_probability (m:ℕ):IsProbabilityMeasure (sharpFreqNorm m):=by
  constructor
  rw[sharpFreqNorm,smul_apply,smul_eq_mul,freqBall,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  norm_num only[one_mul]
  exact ENNReal.inv_mul_cancel (freqMass_pos m (by norm_num)).ne' (freqMass_ne_top m 2)

theorem sharpFreqNorm_support (m:ℕ):∀ᵐx∂sharpFreqNorm m,‖x‖≤2:=by
  have H:sharpFreqNorm m (ball 0 2)ᶜ=0:=by
    rw[sharpFreqNorm,smul_apply,smul_eq_mul,freqBall,Measure.restrict_apply measurableSet_ball.compl]
    norm_num
  filter_upwards [(show ∀ᵐx∂sharpFreqNorm m,x∈ball 0 2 from ae_iff.mpr H)] with x hx
  exact (by simpa[mem_ball,dist_zero_right] using hx : ‖x‖<2).le

theorem sharpFreqBase_probability (m:ℕ):IsProbabilityMeasure (sharpFreqBase m):=by
  constructor
  rw[sharpFreqBase,smul_apply,smul_eq_mul,rawDifference,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,show (univ:Set (EVec m×EVec m))=(univ:Set (EVec m))×ˢuniv by simp,
    Measure.prod_prod,freqBall,Measure.restrict_apply MeasurableSet.univ,univ_inter,pow_two]
  rw[show (2:ℝ)*1=2 by norm_num]
  change ((freqMass m 2)⁻¹*(freqMass m 2)⁻¹)*((freqMass m 2)*(freqMass m 2))=1
  rw[show ((freqMass m 2)⁻¹*(freqMass m 2)⁻¹)*(freqMass m 2*freqMass m 2)=
    ((freqMass m 2)⁻¹*freqMass m 2)*((freqMass m 2)⁻¹*freqMass m 2) by ac_rfl,
    ENNReal.inv_mul_cancel (freqMass_pos m (by norm_num)).ne' (freqMass_ne_top m 2),one_mul]

theorem sharpFreqBase_dominated (m:ℕ):
    sharpFreqBase m≤(freqMass m 2)⁻¹•volume.restrict (closedBall 0 4):=by
  apply Measure.le_iff.mpr
  intro S hS
  have H:=rawDifference_upper m (R:=1) zero_lt_one S
  simp only[mul_one,smul_apply,smul_eq_mul] at H
  rw[sharpFreqBase,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  refine (mul_le_mul_right H _).trans_eq ?_
  rw[pow_two,mul_assoc,←mul_assoc ((freqMass m 2)⁻¹) (freqMass m 2),
    ENNReal.inv_mul_cancel (freqMass_pos m (by norm_num)).ne' (freqMass_ne_top m 2),one_mul]

theorem sharpFreqBase_kernel (m:ℕ)(z:EVec m):
    inverseKernel (sharpFreqBase m) (fun _=>1) z=‖fourierMeasure (sharpFreqNorm m) z‖^2:=by
  rw[show inverseKernel (sharpFreqBase m) (fun _=>1) z =
    (((freqMass m 2)⁻¹)^2).toReal*inverseKernel (rawDifference m 1) (fun _=>1) z from by
      unfold inverseKernel sharpFreqBase
      rw[integral_smul_measure,smul_eq_mul],rawDifference_inverseKernel]
  rw[sharpFreqNorm,fourierMeasure_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.toReal_pow,mul_pow]

theorem sharpFreqBase_kernel_nonneg (m:ℕ)(z:EVec m):0 ≤ inverseKernel (sharpFreqBase m) (fun _=>1) z:=by
  rw[sharpFreqBase_kernel];positivity

theorem sharpFreqBase_kernel_near (m:ℕ)(z:EVec m)(hz:‖z‖≤3/1000):
    1/4 ≤ inverseKernel (sharpFreqBase m) (fun _=>1) z:=by
  letI:=sharpFreqNorm_probability m
  have H:=actual_fourierMeasure_compact_lipschitz (sharpFreqNorm m) (B:=2) (by norm_num)
    (sharpFreqNorm_support m) z 0
  rw[sub_zero,show fourierMeasure (sharpFreqNorm m) 0=1 by simp[fourierMeasure]] at H
  have hL:‖fourierMeasure (sharpFreqNorm m) z‖≥1/2:=by
    have H':4*Real.pi*2*‖z‖≤1/2:=by
      nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_left hz (show 0 ≤ Real.pi by positivity)]
    have hTri:=norm_sub_le (fourierMeasure (sharpFreqNorm m) z) (fourierMeasure (sharpFreqNorm m) z-1)
    rw[sub_sub_cancel,norm_one] at hTri
    linarith
  rw[sharpFreqBase_kernel]
  nlinarith [sq_nonneg (‖fourierMeasure (sharpFreqNorm m) z‖-1/2)]

theorem actual_inverseKernel_adjoint_map {d:ℕ}(ω:Measure (EVec d))[IsFiniteMeasure ω]
    (A:EVec d →L[ℝ] EVec d)(z:EVec d):
    inverseKernel (ω.map A.adjoint) (fun _=>1) z=inverseKernel ω (fun _=>1) (A z):=by
  unfold inverseKernel
  simp only[one_mul]
  rw[integral_map A.adjoint.continuous.aemeasurable (by unfold phase;fun_prop)]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold phase
  rw[real_inner_smul_right,real_inner_smul_right,←A.adjoint_inner_right]

end
end R545.Actual
