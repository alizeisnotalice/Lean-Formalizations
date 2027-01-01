module
public import R587.ActualCornerWaveNormalizedError
public import R587.ActualCircleVarianceBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex

theorem cornerPhase_circle (s η:ℝ):
    toeplitzPhase s*(Circle.exp η:Circle).val=toeplitzPhase (s+η):=by
  rw [←toeplitzPhase_mul_add]
  congr 1
  simp [Circle.coe_exp,toeplitzPhase,mul_comm]

theorem cornerPhase_circle_inv (s η:ℝ):
    toeplitzPhase s*((Circle.exp η)⁻¹:Circle).val=toeplitzPhase (s-η):=by
  rw [sub_eq_add_neg,←toeplitzPhase_mul_add]
  congr 1
  rw [Circle.coe_inv,toeplitzPhase_neg,Complex.star_def]
  simp [Circle.coe_exp,toeplitzPhase,←Complex.exp_conj,Complex.exp_neg,mul_comm]

theorem cornerUsefulPlus_circle {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(s η:ℝ):
    cornerUsefulPlus δ s η=circleWave δ s hδ hδ1 (Circle.exp η):=by
  change blaschkeWave δ (toeplitzPhase (s+η))=blaschkeWave δ (toeplitzPhase s*(Circle.exp η:Circle).val)
  rw [cornerPhase_circle]

theorem cornerUsefulMinus_circle {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(s η:ℝ):
    cornerUsefulMinus δ s η=circleWaveReverse δ s hδ hδ1 (Circle.exp η):=by
  change blaschkeWave δ (toeplitzPhase (s-η))=blaschkeWave δ (toeplitzPhase s*((Circle.exp η)⁻¹:Circle).val)
  rw [cornerPhase_circle_inv]

theorem cornerUsefulPlus_continuous {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(s:ℝ):
    Continuous (cornerUsefulPlus δ s):=by
  convert (circleWave δ s hδ hδ1).continuous.comp Circle.exp.continuous using 1
  funext η
  exact cornerUsefulPlus_circle hδ hδ1 s η

theorem cornerUsefulMinus_continuous {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(s:ℝ):
    Continuous (cornerUsefulMinus δ s):=by
  convert (circleWaveReverse δ s hδ hδ1).continuous.comp Circle.exp.continuous using 1
  funext η
  exact cornerUsefulMinus_circle hδ hδ1 s η

theorem cornerAngleMeasure_nonneg_circle_bound {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1/3)
    (f:C(Circle,ℝ))(hf:∀z,0≤f z):
    ∫θ,f (Circle.exp (θ-Real.pi/2)) ∂cornerAngleMeasure σ≤
      (4*Real.pi)*(∫z,f z ∂circleProbability):=by
  let g:ℝ→ℝ:=fun η=>f (Circle.exp η)
  have hg:Continuous g:=f.continuous.comp Circle.exp.continuous
  have hShift:Continuous (fun θ:ℝ=>g (θ-Real.pi/2)):=hg.comp (continuous_id.sub continuous_const)
  rw [cornerAngleMeasure_integral hσ (by linarith)]
  calc
    _≤∫θ in (0:ℝ)..Real.pi,2*g (θ-Real.pi/2):=by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le
        (((cornerDensity_cont hσ (by linarith)).mul hShift).intervalIntegrable 0 Real.pi)
        ((continuous_const.mul hShift).intervalIntegrable 0 Real.pi)
      intro θ hθ
      exact mul_le_mul_of_nonneg_right (cornerDensity_upper hσ hσ1 θ) (hf _)
    _=2*(∫η in -Real.pi/2..Real.pi/2,g η):=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
      congr 2 <;> ring
    _≤2*(∫η in (-Real.pi/2)..(-Real.pi/2+2*Real.pi),g η):=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi/2≤Real.pi/2),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi/2≤ -Real.pi/2+2*Real.pi)]
      exact setIntegral_mono_set (hg.intervalIntegrable (-Real.pi/2) (-Real.pi/2+2*Real.pi)).1
        (ae_of_all _ (fun η=>hf _)) (ae_of_all _ (Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
    _=2*(∫η in (0:ℝ)..2*Real.pi,g η):=by
      congr 1
      simpa only [zero_add] using (show Function.Periodic g (2*Real.pi) from
        fun η=>congrArg f (Circle.periodic_exp η)).intervalIntegral_add_eq (-Real.pi/2) 0
    _=_:=by
      rw [circleProbability_real_integral]
      change 2*(∫η in (0:ℝ)..2*Real.pi,g η)=_
      field_simp [Real.pi_ne_zero]
      <;> ring

theorem cornerUseful_sum_mass {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1/3)(hδ:0<δ)(hδ1:δ≤1)(s:ℝ):
    ∫θ,‖cornerUsefulPlus δ s (θ-Real.pi/2)‖^2+‖cornerUsefulMinus δ s (θ-Real.pi/2)‖^2
      ∂cornerAngleMeasure σ≤16*Real.pi*δ:=by
  let A:=circleWave δ s hδ hδ1
  let B:=circleWaveReverse δ s hδ hδ1
  let f:C(Circle,ℝ):=⟨fun z=>‖A z‖^2+‖B z‖^2,(A.continuous.norm.pow 2).add (B.continuous.norm.pow 2)⟩
  have H:=cornerAngleMeasure_nonneg_circle_bound hσ hσ1 f (fun _=>by dsimp [f];positivity)
  have hA:Integrable (fun z:Circle=>‖A z‖^2) circleProbability:=
    (A.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB:Integrable (fun z:Circle=>‖B z‖^2) circleProbability:=
    (B.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫θ,‖A (Circle.exp (θ-Real.pi/2))‖^2+‖B (Circle.exp (θ-Real.pi/2))‖^2 ∂cornerAngleMeasure σ)≤
    (4*Real.pi)*(∫z,‖A z‖^2+‖B z‖^2 ∂circleProbability) at H
  rw [integral_add hA hB] at H
  rw [show (∫z,‖A z‖^2 ∂circleProbability)=2*δ from circleWave_mass δ s hδ hδ1,
    show (∫z,‖B z‖^2 ∂circleProbability)=2*δ from circleWaveReverse_mass δ s hδ hδ1] at H
  simpa only [cornerUsefulPlus_circle hδ hδ1,cornerUsefulMinus_circle hδ hδ1,show (4*Real.pi)*(2*δ+2*δ)=16*Real.pi*δ by ring] using H

end R587
