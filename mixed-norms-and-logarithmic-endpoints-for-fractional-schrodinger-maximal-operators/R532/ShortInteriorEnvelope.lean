module
public import R532.ShortInteriorKernel
public import R532.ShortInteriorYoung
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorEnvelope (x:ℝ):ℝ:=(1+|x|)^(-2:ℝ)

theorem shortInteriorEnvelope_nonneg (x:ℝ):0≤shortInteriorEnvelope x:=by
  unfold shortInteriorEnvelope
  positivity

theorem shortInteriorEnvelope_le_one (x:ℝ):shortInteriorEnvelope x≤1:=by
  unfold shortInteriorEnvelope
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by norm_num)

theorem shortInteriorEnvelope_measurable:Measurable shortInteriorEnvelope:=
  (continuous_const.add continuous_abs).measurable.pow_const _

theorem shortInteriorEnvelope_integrable:Integrable shortInteriorEnvelope:=by
  unfold shortInteriorEnvelope
  simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (r:=2) (by norm_num))

theorem shortInteriorEnvelope_compare (x:ℝ):
    (if |x|≤1 then 1 else (|x|⁻¹)^2)≤4*shortInteriorEnvelope x:=by
  unfold shortInteriorEnvelope
  rw [Real.rpow_neg (by positivity)]
  norm_num
  have hx:0<1+|x|:=by positivity
  by_cases h:|x|≤1
  · rw [if_pos h]
    apply (le_div_iff₀ (by positivity:0<(1+|x|)^2)).2
    nlinarith [mul_nonneg (abs_nonneg x) (show 0≤1-|x| by linarith)]
  · rw [if_neg h,←sq_abs x]
    have hX:1 < |x| :=lt_of_not_ge h
    rw [←div_eq_mul_inv,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg (|x|-1),mul_nonneg (abs_nonneg x) (show 0≤|x|-1 by linarith)]

theorem shortInteriorKernel_envelope (m:ℝ→ℂ)(hm:ContDiff ℝ 2 m)
    (hs:Function.support m⊆Icc (-2:ℝ) 2){M:ℝ}(hM:0≤M)
    (hbound:∀η∈Icc (-3:ℝ) 3,‖m η‖≤M∧‖deriv m η‖≤M∧‖deriv (deriv m) η‖≤M)
    {N:ℝ}(hN:0<N)(x:ℝ):
    ‖shortInteriorKernel (fun η=>m (η/N)) x‖≤24*M*N*shortInteriorEnvelope (N*x):=by
  rw [shortInteriorKernel_dilate m hN x,norm_mul,Complex.norm_real,Real.norm_of_nonneg hN.le]
  have H:=shortInteriorKernel_compact_bound m hm hs hM hbound (N*x)
  have hE:=shortInteriorEnvelope_compare (N*x)
  calc
    _≤N*(6*M*(if |N*x|≤1 then 1 else (|N*x|⁻¹)^2)):=mul_le_mul_of_nonneg_left H hN.le
    _≤N*(6*M*(4*shortInteriorEnvelope (N*x))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) hN.le
    _=_:=by ring

theorem shortInteriorEnvelope_integral_pow_le {r:ℝ}(hr:1≤r):
    (∫⁻x,ENNReal.ofReal (shortInteriorEnvelope x)^r)≤
      ENNReal.ofReal (∫x,shortInteriorEnvelope x):=by
  rw [ofReal_integral_eq_lintegral_ofReal shortInteriorEnvelope_integrable (ae_of_all _ shortInteriorEnvelope_nonneg)]
  apply lintegral_mono
  intro x
  change (ENNReal.ofReal (shortInteriorEnvelope x))^r≤ENNReal.ofReal (shortInteriorEnvelope x)
  exact ENNReal.rpow_le_self_of_le_one (by simpa using ENNReal.ofReal_le_ofReal (shortInteriorEnvelope_le_one x)) hr

end
end R532
