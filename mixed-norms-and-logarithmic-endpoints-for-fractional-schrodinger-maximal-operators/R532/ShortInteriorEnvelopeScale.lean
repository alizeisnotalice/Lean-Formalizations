module
public import R532.ShortInteriorEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorKernelMass:ℝ:=∫x,shortInteriorEnvelope x

theorem shortInteriorKernelMass_nonneg:0≤shortInteriorKernelMass:=integral_nonneg shortInteriorEnvelope_nonneg

theorem shortInteriorEnvelope_pow_integrable {r:ℝ}(hr:1≤r):Integrable (fun x=>shortInteriorEnvelope x^r):=by
  refine shortInteriorEnvelope_integrable.mono' (shortInteriorEnvelope_measurable.pow_const _).aestronglyMeasurable ?_
  apply ae_of_all _
  intro x
  rw [Real.norm_of_nonneg (by positivity [shortInteriorEnvelope_nonneg x])]
  exact Real.rpow_le_self_of_le_one (shortInteriorEnvelope_nonneg x) (shortInteriorEnvelope_le_one x) hr

theorem shortInteriorEnvelope_scaled_integral {N r:ℝ}(hN:0<N)(hr:1≤r):
    (∫⁻x,ENNReal.ofReal (shortInteriorEnvelope (N*x))^r)≤
      ENNReal.ofReal (shortInteriorKernelMass/N):=by
  have hR:0≤r:=by linarith
  have hI:Integrable (fun x=>shortInteriorEnvelope (N*x)^r):=
    (integrable_comp_mul_left_iff _ hN.ne').2 (shortInteriorEnvelope_pow_integrable hr)
  have hE:∀x:ℝ,(ENNReal.ofReal (shortInteriorEnvelope (N*x)))^r=ENNReal.ofReal (shortInteriorEnvelope (N*x)^r):=fun x=>ENNReal.ofReal_rpow_of_nonneg (shortInteriorEnvelope_nonneg (N*x)) hR
  simp_rw [hE]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>by positivity [shortInteriorEnvelope_nonneg (N*x)]),
      Measure.integral_comp_mul_left (fun x=>shortInteriorEnvelope x^r) N,
      abs_of_pos (inv_pos.mpr hN),smul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
  exact integral_mono (shortInteriorEnvelope_pow_integrable hr) shortInteriorEnvelope_integrable
    (fun x=>Real.rpow_le_self_of_le_one (shortInteriorEnvelope_nonneg x) (shortInteriorEnvelope_le_one x) hr)

theorem shortInteriorEnvelope_convolution {p q r:ℝ}(hp:0<p)(hq:1<q)(hr:1≤r)(hpq:p≤q)(hrq:r≤q)
    (hs:1/p+1/r=1+1/q){N:ℝ}(hN:0<N) {M:ℝ}(hM:0≤M)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻x,shortInteriorConvolution (fun y=>ENNReal.ofReal (24*M*N*shortInteriorEnvelope (N*y))) f x ^ q)^(1/q)
       ≤ ENNReal.ofReal (24*M*N^(1-1/r)*shortInteriorKernelMass^(1/r))*(∫⁻x,f x^p)^(1/p):=by
  let K:=fun y:ℝ=>ENNReal.ofReal (24*M*N*shortInteriorEnvelope (N*y))
  have hK:Measurable K:=ENNReal.measurable_ofReal.comp (measurable_const.mul (shortInteriorEnvelope_measurable.comp (by fun_prop)))
  have H:=shortInteriorConvolution_young hK hf hp hq (by linarith:0<r) hpq hrq hs
  have H':=ENNReal.rpow_le_rpow H (by positivity:0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/q),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show q/p*(1/q)=1/p by field_simp,show q/r*(1/q)=1/r by field_simp] at H'
  change (∫⁻x,shortInteriorConvolution K f x ^ q)^(1/q)≤_
  refine H'.trans ?_
  rw [mul_comm]
  apply mul_le_mul_left
  have hR:0≤r:=by linarith
  have hMul:∀y:ℝ,K y^r=(ENNReal.ofReal (24*M*N))^r*(ENNReal.ofReal (shortInteriorEnvelope (N*y)))^r:=by
    intro y
    unfold K
    rw [ENNReal.ofReal_mul (by positivity:0≤24*M*N),ENNReal.mul_rpow_of_nonneg _ _ hR]
  simp_rw [hMul]
  have hMeas:Measurable (fun x:ℝ=>(ENNReal.ofReal (shortInteriorEnvelope (N*x)))^r):=(ENNReal.measurable_ofReal.comp (shortInteriorEnvelope_measurable.comp (by fun_prop))).pow_const r
  rw [lintegral_const_mul _ hMeas]
  have hA:=shortInteriorEnvelope_scaled_integral hN hr
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right hA ((ENNReal.ofReal (24*M*N))^r)) (by positivity:0≤1/r)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/r),←ENNReal.rpow_mul,
    show r*(1/r)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity [shortInteriorKernelMass_nonneg]) (by positivity:0≤1/r),
    ←ENNReal.ofReal_mul (by positivity:0≤24*M*N)]
  congr 1
  rw [Real.div_rpow shortInteriorKernelMass_nonneg hN.le,Real.rpow_sub hN,Real.rpow_one]
  ring

end
end R532
