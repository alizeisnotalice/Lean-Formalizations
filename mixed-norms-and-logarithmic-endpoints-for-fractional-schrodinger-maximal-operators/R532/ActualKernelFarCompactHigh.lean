module
public import R532.ActualKernelFarGeneralAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFar_compact_high {α δ r t s M b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (hδ:δ=1∨δ= -1)(hr:1≤r)(ht:|t| ≤1)(hb:1≤b)(hM:0<M)
    (w:ℝ→ℝ)(hw:ContDiff ℝ ∞ w)
    (hBound:∀y≥1,|w y|≤M*y^(-s/2)∧|deriv w y|≤M*y^(-s/2-1)∧|deriv (deriv w) y|≤M*y^(-s/2-2))
    (hW1:w 1=0)(hWb:w b=0)(hD1:deriv w 1=0)(hDb:deriv w b=0):
    ‖∫x in 1..b,(w x:ℂ)*actualPhaseExp (actualEnvelopePhase α (δ*r) t) x‖≤
      M*((1-α)⁻¹^2+5*(1-α)⁻¹^3+3*(1-α)⁻¹^4)/(s/2+1)/r^2:=by
  let l:=(1-α)⁻¹
  have hl:0<l:=inv_pos.mpr (sub_pos.mpr hα1)
  let D:=M*(l^2+5*l^3+3*l^4)
  have hD:0<D:=by dsimp[D];positivity
  have hr0:0<r:=zero_lt_one.trans_le hr
  let A:ℝ→ℂ:=fun x=>(w x:ℂ)
  let dA:ℝ→ℂ:=fun x=>((deriv w x:ℝ):ℂ)
  let ddA:ℝ→ℂ:=fun x=>((deriv (deriv w) x:ℝ):ℂ)
  let f:=actualEnvelopePhase α (δ*r) t
  let u:=actualEnvelopeSlope α (δ*r) t
  let du:=actualEnvelopeCurvature α t
  let ddu:=actualFarCurvatureD α t
  let P:=actualPhaseExp f
  let J:=actualIBPTwiceAmplitude A dA ddA u du ddu
  have hdw:= (contDiff_infty_iff_deriv.mp hw).2
  have hA:Continuous A:=Complex.continuous_ofReal.comp hw.continuous
  have hdA:Continuous dA:=Complex.continuous_ofReal.comp hdw.continuous
  have hddA:Continuous ddA:=Complex.continuous_ofReal.comp (contDiff_infty_iff_deriv.mp hdw).2.continuous
  have hf:Continuous f:=actualEnvelopePhase_continuous hα _ _
  have hu:=actualEnvelopeSlope_continuousOn α (δ*r) t (a:=1) (b:=b) zero_lt_one
  have hdu:=actualEnvelopeCurvature_continuousOn α t (a:=1) (b:=b) zero_lt_one
  have hddu:=actualFarCurvatureD_continuousOn α t (a:=1) (b:=b) zero_lt_one
  have hNZ (x:ℝ)(hx:x∈Icc (1:ℝ) b):u x≠0:=abs_pos.mp ((mul_pos (sub_pos.mpr hα1) hr0).trans_le
    (actualFarPhase_bounds hα hα1 hδ hr ht hx.1).1)
  have hDA (x:ℝ):HasDerivAt A (dA x) x:=(hw.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hdDA (x:ℝ):HasDerivAt dA (ddA x) x:=(hdw.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hEq:=actualOscillation_IBP_twice hb f u du ddu hf.continuousOn hu hdu hddu
    (fun x hx=>actualEnvelopePhase_hasDeriv α (δ*r) t (zero_lt_one.trans_le hx.1))
    (fun x hx=>actualEnvelopeSlope_hasDeriv α (δ*r) t (zero_lt_one.trans_le hx.1))
    (fun x hx=>actualFarCurvature_hasDeriv α t (zero_lt_one.trans_le hx.1))
    hNZ A dA ddA hA.continuousOn hdA.continuousOn hddA.continuousOn (fun x _=>hDA x) (fun x _=>hdDA x)
    (by simp [A,hW1]) (by simp [A,hWb]) (by simp [dA,hD1]) (by simp [dA,hDb])
  change ‖∫x in 1..b,A x*actualPhaseExp f x‖≤_
  rw [hEq]
  have hJc:ContinuousOn J (Icc (1:ℝ) b):=by
    have HH:=Complex.continuous_ofReal.comp_continuousOn hu
    have HD:=Complex.continuous_ofReal.comp_continuousOn hdu
    have HDD:=Complex.continuous_ofReal.comp_continuousOn hddu
    have hz(x:ℝ)(hx:x∈Icc (1:ℝ) b):(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hNZ x hx)
    unfold J actualIBPTwiceAmplitude
    exact ((((hddA.continuousOn.div (HH.pow 2) (fun x hx=>pow_ne_zero _ (hz x hx))).sub
      (((continuousOn_const.mul hdA.continuousOn).mul HD).div (HH.pow 3) (fun x hx=>pow_ne_zero _ (hz x hx)))).sub
      ((hA.continuousOn.mul HDD).div (HH.pow 3) (fun x hx=>pow_ne_zero _ (hz x hx)))).add
      (((continuousOn_const.mul hA.continuousOn).mul (HD.pow 2)).div (HH.pow 4) (fun x hx=>pow_ne_zero _ (hz x hx)))).neg
  refine (intervalIntegral.norm_integral_le_integral_norm hb).trans ?_
  have H:(∫x in 1..b,‖J x*P x‖)≤∫x in 1..b,(D/r^2)*x^(-s/2-2):=by
    apply intervalIntegral.integral_mono_on hb
      ((hJc.mul (actualPhaseExp_continuousOn hf.continuousOn)).norm.intervalIntegrable_of_Icc hb)
      ((continuousOn_const.mul (actualRpow_continuousOn_positive zero_lt_one _)).intervalIntegrable_of_Icc hb)
    intro x hx
    change ‖J x*P x‖≤_
    rw [norm_mul,show ‖P x‖=1 from actualPhaseExp_norm _ _,mul_one]
    exact (actualFar_general_two_amplitudes w hα hα1 hδ hr ht hx.1 hM hBound).2
  refine H.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hI:=actualFar_power_integral (β:=s/2+1) (by positivity) zero_lt_one hb
  rw [show -(s/2+1)-1= -s/2-2 by ring,Real.one_rpow] at hI
  change _≤D/(s/2+1)/r^2
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)

end
end R532
