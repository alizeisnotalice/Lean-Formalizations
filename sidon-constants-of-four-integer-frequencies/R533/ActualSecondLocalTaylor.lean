module
public import R533.ActualSpecialDualOrbit
public import R533.ActualSecondValueLower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

@[expose] public section
namespace R533.Actual
open Real Complex Set MeasureTheory Finset
open scoped BigOperators Interval
noncomputable section

theorem cis_linear_remainder_bound (x:ℝ):‖cis x-1-(x:ℂ)*Complex.I‖≤x^2/2:=by
  let F:ℝ→ℂ:=fun t=>cis t-1-(t:ℂ)*Complex.I
  have hF(t:ℝ):HasDerivAt F ((cis t-1)*Complex.I) t:=by
    unfold F cis
    simp only[Circle.coe_exp]
    have H:=(((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I).cexp.sub_const 1).sub
      ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I)
    convert H using 1
    · funext u
      simp[Pi.sub_apply,Complex.ofRealCLM_apply]
    · simp[Complex.ofRealCLM_apply] <;> ring
  have hc:Continuous F:=continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  have hd:Differentiable ℝ F:=fun t=>(hF t).differentiableAt
  have hD(t:ℝ):‖deriv F t‖≤|t|:=by
    rw[(hF t).deriv,norm_mul,Complex.norm_I,mul_one]
    unfold cis
    rw[Circle.coe_exp,mul_comm]
    exact Real.norm_eq_abs t ▸ Real.norm_exp_I_mul_ofReal_sub_one_le
  have h0:F 0=0:=by simp[F,cis_zero]
  change ‖F x‖≤x^2/2
  by_cases hx:0≤x
  · have H:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=F) (B:=fun t=>t) hx
      hc.continuousOn hd.differentiableOn (Filter.Eventually.of_forall fun t ht=>by
        simpa[abs_of_nonneg (le_of_lt ht.1)] using hD t) (continuous_id.intervalIntegrable 0 x)
    rw[h0,sub_zero] at H
    have he:(∫t in (0:ℝ)..x,t)=x^2/2:=by
      simpa using (integral_pow (a:=0) (b:=x) (n:=1))
    rwa[he] at H
  · have hx':x≤0:=le_of_not_ge hx
    have H:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=F) (B:=fun t=>-t) hx'
      hc.continuousOn hd.differentiableOn (Filter.Eventually.of_forall fun t ht=>by
        simpa[abs_of_nonpos (le_of_lt ht.2)] using hD t) (continuous_id.neg.intervalIntegrable x 0)
    rw[h0,zero_sub,norm_neg] at H
    have he:(∫t in x..(0:ℝ),-t)=x^2/2:=by
      rw[intervalIntegral.integral_neg]
      rw[show (∫t in x..(0:ℝ),t)=-(x^2)/2 by simpa using (integral_pow (a:=x) (b:=0) (n:=1))]
      ring
    rwa[he] at H

theorem cos_local_quad {x:ℝ}(hx:|x|≤17/100):Real.cos x≤1-(49/100:ℝ)*x^2:=by
  have H:=Real.cos_le_one_sub_sq_div_two_add_pow_four x
  have hs:x^2≤(17/100:ℝ)^2:=by
    rw[←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

theorem complex_norm_le_re_plus_im_sq {z:ℂ}(h:0<z.re):‖z‖≤z.re+z.im^2/(2*z.re):=by
  have hD:0<2*z.re:=by positivity
  have hn:0≤z.re+z.im^2/(2*z.re):=by positivity
  apply le_of_sq_le_sq _ hn
  rw[Complex.sq_norm,Complex.normSq_apply]
  have he:z.re^2+z.im^2+(z.im^2/(2*z.re))^2=(z.re+z.im^2/(2*z.re))^2:=by
    field_simp
    ring
  rw[←he]
  nlinarith[sq_nonneg (z.im^2/(2*z.re))]
end
end R533.Actual
