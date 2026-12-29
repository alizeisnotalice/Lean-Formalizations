module
public import R532.CFJLZ36.AnnulusKernel

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

def annulusKernel (α s N t x:ℝ):ℂ:=actualSmoothTruncatedKernel dyadicCutoff 4 N α s 0 0 0 t x

theorem physicalRay_scaled {α:ℝ}(hα:0<α){N:ℝ}(hN:1≤N)(s δ t x:ℝ){y:ℝ}(hy:0≤y):
    (dyadicCutoff (N*y/N):ℂ)*actualFractionalPhysicalRayIntegrand α δ s 0 0 0 t x (N*y)=
      ((N^(-s):ℝ):ℂ)*(annulusA s N y:ℂ)*actualPhaseExp (fun z=>δ*(N*x)*z+(N^α*t)*z^α) y:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese (N*y):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have he:N*y/N=y:=by field_simp
  rw [he,annulusA,actualBesselWeight_exact s 0 0 0 hN]
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  dsimp only
  rw [abs_of_nonneg (mul_nonneg hN0.le hy),Real.mul_rpow hN0.le hy]
  have hp:δ*x*(N*y)+t*(N^α*y^α)=δ*(N*x)*y+(N^α*t)*y^α:=by ring
  rw [hp]
  simp only [actualLogWeight,Real.rpow_zero,one_mul,div_one]
  rw [Real.div_rpow hJ.le hN0.le]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN0 (-s)).ne']
  <;> ring

theorem physicalRay_integral_scaled {α:ℝ}(hα:0<α){N:ℝ}(hN:1≤N)(s δ t x:ℝ):
    (∫ξ in (0:ℝ)..N*4,(dyadicCutoff (ξ/N):ℂ)*actualFractionalPhysicalRayIntegrand α δ s 0 0 0 t x ξ)=
      ((N^(1-s):ℝ):ℂ)*(∫y in (1/4:ℝ)..4,(annulusA s N y:ℂ)*
        actualPhaseExp (fun z=>δ*(N*x)*z+(N^α*t)*z^α) y):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  let f:=fun ξ=> (dyadicCutoff (ξ/N):ℂ)*actualFractionalPhysicalRayIntegrand α δ s 0 0 0 t x ξ
  let F:=fun y=>(annulusA s N y:ℂ)*actualPhaseExp (fun z=>δ*(N*x)*z+(N^α*t)*z^α) y
  have hF:Continuous F:=(Complex.continuous_ofReal.comp (annulusA_smooth s N).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add
      (continuous_const.mul (Real.continuous_rpow_const hα.le)))).mul continuous_const))
  have hf:Continuous f:=(Complex.continuous_ofReal.comp (dyadicCutoff_smooth.continuous.comp (continuous_id.div_const _))).mul
      (actualFractionalPhysicalRay_continuous hα δ s 0 0 0 t x)
  have he:(∫y in (0:ℝ)..4,f (N*y))=((N^(-s):ℝ):ℂ)*(∫y in (0:ℝ)..4,F y):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num:0≤(4:ℝ))] at hy
    simpa only [f,F,mul_assoc] using physicalRay_scaled hα hN s δ t x hy.1
  rw [intervalIntegral.integral_comp_mul_left f hN0.ne',mul_zero] at he
  have h0:(∫y in (0:ℝ)..(1/4),F y)=0:=by
    rw [←intervalIntegral.integral_zero (a:=0) (b:=1/4) (μ:=volume) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num:0≤(1/4:ℝ))] at hy
    have hS:|y|≤1/2:=by rw [abs_of_nonneg hy.1];linarith [hy.2]
    simp [F,annulusA,dyadicCutoff_zero_small hS]
  have hA:=intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (μ:=volume) 0 (1/4)) (hF.intervalIntegrable (μ:=volume) (1/4) 4)
  rw [h0,zero_add] at hA
  rw [←hA] at he
  have hN':(N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hN0.ne'
  change (∫ξ in (0:ℝ)..N*4,f ξ)=_
  change ((N⁻¹:ℝ):ℂ)*(∫ξ in 0..N*4,f ξ)=_ at he
  have H:=congrArg (fun z:ℂ=>(N:ℂ)*z) he
  rw [←mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀ hN',one_mul] at H
  refine H.trans ?_
  have hc:N*N^(-s)=N^(1-s):=by
    calc
      _=N^(1:ℝ)*N^(-s):=by rw [Real.rpow_one]
      _=N^(1-s):=by rw [←Real.rpow_add hN0,show 1 + -s=1-s by ring]
  rw [←mul_assoc,←Complex.ofReal_mul,hc]

theorem annulusKernel_scaled {α:ℝ}(hα:0<α){N:ℝ}(hN:1≤N)(s t x:ℝ):
    annulusKernel α s N t x=
      ((N^(1-s)/(2*Real.pi):ℝ):ℂ)*normalizedKernel α s N (N*x) (N^α*t):=by
  unfold annulusKernel
  rw [actualSmoothTruncatedKernel_split hα _ dyadicCutoff_smooth.continuous dyadicCutoff_even
    (by norm_num:0<(4:ℝ)) (zero_lt_one.trans_le hN),
    physicalRay_integral_scaled hα hN,physicalRay_integral_scaled hα hN]
  simp only [one_mul,neg_one_mul,normalizedKernel]
  push_cast
  ring

end
end R532.CFJLZ36
