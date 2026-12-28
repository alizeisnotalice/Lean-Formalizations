module
public import R552.ActualDiskWDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def diskAuxiliaryE (α:Multiset ℂ)(p r I:ℝ)(M:ℂ→ℂ)(z:ℂ):ℂ:=
  diskAnalyticPower α p r z/M z/(Real.sqrt I:ℂ)

theorem diskAuxiliaryE_analytic {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))(hDen:∀z:ℂ,‖z‖≤1→M z≠0):
    AnalyticOnNhd ℂ (diskAuxiliaryE α p r I M) (Metric.closedBall 0 1):=by
  intro z hz
  have hZ:‖z‖≤1:=by simpa[Metric.mem_closedBall,dist_zero_right] using hz
  exact ((diskAnalyticPower_analyticAt α p r (fun t ht=>(mul_le_of_le_one_right (norm_nonneg t) hZ).trans_lt (hα t ht))
    (by rw[abs_of_pos hr0];exact (mul_le_of_le_one_right hr0.le hZ).trans_lt hr1)).div (hM z hz) (hDen z hZ)).div_const

theorem diskAuxiliaryE_ne_zero {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}(hI:0<I)
    (hDen:∀z:ℂ,‖z‖≤1→M z≠0){z:ℂ}(hz:‖z‖≤1):diskAuxiliaryE α p r I M z≠0:=
  div_ne_zero (div_ne_zero (diskAnalyticPower_ne_zero α p r z) (hDen z hz))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hI).ne')

theorem diskAuxiliaryE_zero {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}(hM:M 0=1):
    diskAuxiliaryE α p r I M 0=(1/Real.sqrt I:ℝ):=by
  unfold diskAuxiliaryE
  rw[diskAnalyticPower_zero,hM,div_one,Complex.ofReal_div,Complex.ofReal_one]

theorem diskTheta_norm_algebra {M:ℂ}(hM:M≠0):
    1-‖1-M⁻¹‖^2=(2*M.re-1)/‖M‖^2:=by
  rw[show 1-M⁻¹=(M-1)/M by field_simp[hM],norm_div,div_pow]
  have he:‖M‖^2-‖M-1‖^2=2*M.re-1:=by
    simp only[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    ring
  rw[←he]
  field_simp[norm_ne_zero_iff.mpr hM]

theorem diskAuxiliaryE_boundary_norm {α:Multiset ℂ}{p r I:ℝ}{M J:ℂ→ℂ}(hI:0<I)
    (hDen:∀z:ℂ,‖z‖≤1→M z≠0)
    (hM:∀z:ℂ,‖z‖=1→2*(M z).re=1+diskBoundaryDensity α p r I z)
    (hJ:∀z:ℂ,‖z‖=1→‖J z‖=‖diskThetaExtended M z‖):
    ∀z:ℂ,‖z‖=1→‖diskAuxiliaryE α p r I M z‖^2=1-‖J z‖^2:=by
  intro z hz
  rw[hJ z hz,diskThetaExtended,diskTheta_norm_algebra (hDen z hz.le),hM z hz,add_sub_cancel_left]
  unfold diskAuxiliaryE diskBoundaryDensity
  rw[norm_div,norm_div,div_pow,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hI),Real.sq_sqrt hI.le]
  ring

theorem actual_closed_disk_deriv_eq_of_eqOn {f g:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (Metric.closedBall 0 1))(hg:AnalyticOnNhd ℂ g (Metric.closedBall 0 1))
    (he:∀z:ℂ,‖z‖≤1→f z=g z):
    ∀z:ℂ,‖z‖=1→deriv f z=deriv g z:=by
  apply actual_boundary_eq_of_inner_finite ∅ (by simp) (fun z hz=>(hf z (Metric.mem_closedBall.mpr (by simpa[dist_zero_right,hz]))).deriv.continuousAt)
    (fun z hz=>(hg z (Metric.mem_closedBall.mpr (by simpa[dist_zero_right,hz]))).deriv.continuousAt)
  intro w hw _
  apply Filter.EventuallyEq.deriv_eq
  have hwb:w∈Metric.ball (0:ℂ) 1:=by simpa[Metric.mem_ball,dist_zero_right] using hw
  filter_upwards[Metric.isOpen_ball.mem_nhds hwb] with z hz
  have hh:‖z‖<1:=by simpa[Metric.mem_ball,dist_zero_right] using hz
  exact he z hh.le

/-- Genuine logarithmic derivative from a nonzero analytic function. -/
theorem diskRadialU_hasDerivAt {J:ℂ→ℂ}{z:ℂ}(hJ:AnalyticAt ℂ J z)(hn:J z≠0):
    HasDerivAt (diskRadialU J z) ((z*deriv J z/J z).re) 1:=by
  have hL:HasDerivAt (fun t:ℝ=>(t:ℂ)*z) z 1:=by
    have H:=(Complex.ofRealCLM.hasDerivAt (x:=(1:ℝ))).mul_const z
    simpa using H
  have H0:HasDerivAt J (deriv J z) z:=hJ.differentiableAt.hasDerivAt
  have H:HasDerivAt (fun t:ℝ=>J ((t:ℂ)*z)) (z*deriv J z) 1:=by
    have hh:= (H0.comp_hasFDerivAt_of_eq 1 hL.hasFDerivAt (by simp)).hasDerivAt
    convert hh using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  have hNorm:HasDerivAt (fun t:ℝ=>‖J ((t:ℂ)*z)‖^2)
      (2*((z*deriv J z).re*(J z).re+(z*deriv J z).im*(J z).im)) 1:=by
    have hRe:= (Complex.reCLM.hasFDerivAt.comp 1 H.hasFDerivAt).hasDerivAt
    have hIm:= (Complex.imCLM.hasFDerivAt.comp 1 H.hasFDerivAt).hasDerivAt
    have hRe':HasDerivAt (fun t:ℝ=>(J ((t:ℂ)*z)).re) (z*deriv J z).re 1:=by simpa[Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply] using hRe
    have hIm':HasDerivAt (fun t:ℝ=>(J ((t:ℂ)*z)).im) (z*deriv J z).im 1:=by simpa[Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply] using hIm
    have HH:=(hRe'.pow 2).add (hIm'.pow 2)
    convert HH using 1
    · funext t
      rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only[Pi.pow_apply,Pi.add_apply]
      ring
    · simp only[Complex.ofReal_one,one_mul]
      ring
  have hN:‖J ((1:ℂ)*z)‖^2≠0:=by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hlog:HasDerivAt (fun t:ℝ=>Real.log (‖J ((t:ℂ)*z)‖^2)/2) _ 1:=(hNorm.log hN).div_const 2
  have hfun:(fun t:ℝ=>Real.log (‖J ((t:ℂ)*z)‖^2)/2)=diskRadialU J z:=by
    funext t
    rw[diskRadialU,Real.log_pow]
    norm_num
  rw[hfun] at hlog
  convert hlog using 1
  rw[Complex.div_re,Complex.normSq_eq_norm_sq]
  simp only[Complex.ofReal_one,one_mul]
  ring
end R552
