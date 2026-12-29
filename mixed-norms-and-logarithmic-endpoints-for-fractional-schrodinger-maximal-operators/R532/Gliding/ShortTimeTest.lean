module
public import R532.Gliding.ShortTimeTailSegment
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Interval
noncomputable section

def shortTimeTest (γ R:ℝ)(hR:0<R):GlideSchwartz:=shortWeightedInput (-1) (-γ) (glideCutoffKernel R hR)

theorem shortTimeTest_weighted (γ R:ℝ)(hR:0<R):
    shortWeightedInput 1 γ (shortTimeTest γ R hR)=glideCutoffKernel R hR:=by
  unfold shortTimeTest
  simpa only [neg_neg] using shortWeightedInverse (-1) (-γ) (glideCutoffKernel R hR)

theorem shortTimeTest_norm (γ R:ℝ)(hR:0<R):
    ‖(shortWeightedInput 1 γ (shortTimeTest γ R hR)).toLp 1‖=∫x,‖glideCutoffKernel 1 (by norm_num) x‖:=by
  rw [shortTimeTest_weighted,SchwartzMap.norm_toLp_one,glideCutoffKernel_L1]

def shortTimeTestDensity (α γ R t η:ℝ):ℝ:=
    (1-Real.cos (t*|2*Real.pi*η|^α))*shortInverseWeight γ (2*Real.pi*η)*glideCutoff (η/R)

theorem shortTimeTestDensity_nonneg (α γ R t η:ℝ):0≤shortTimeTestDensity α γ R t η:=by
  unfold shortTimeTestDensity
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (shortInverseWeight_pos γ _).le) (glideCutoff_bounds _).1

theorem shortTimeTestDensity_continuous {α:ℝ}(hα:0<α)(γ R:ℝ):Continuous (fun p:ℝ×ℝ=>shortTimeTestDensity α γ R p.1 p.2):=by
  unfold shortTimeTestDensity
  have H:Continuous (fun p:ℝ×ℝ=>shortInverseWeight γ (2*Real.pi*p.2)):=(shortInverseWeight_continuous γ).comp (by fun_prop)
  have H':Continuous (fun p:ℝ×ℝ=>glideCutoff (p.2/R)):=glideCutoff_smooth.continuous.comp (by fun_prop)
  exact (continuous_const.sub (by fun_prop (disch:=positivity))).mul H |>.mul H'

theorem shortTimeTestDensity_support {α γ R t η:ℝ}(hR:0<R)(hη:2*R≤ |η|):
    shortTimeTestDensity α γ R t η=0:=by
  unfold shortTimeTestDensity
  rw [glideCutoff_zero (by rw [abs_div,abs_of_pos hR];exact (le_div_iff₀ hR).mpr hη),mul_zero]

theorem shortTimeTest_observe {α γ R:ℝ}(hα:0<α)(hR:0<R)(t:ℝ):
    -(shortDifferenceObserve α t (shortTimeTest γ R hR) 0).re=
      ∫η in -2*R..2*R,shortTimeTestDensity α γ R t η:=by
  rw [shortDifferenceObserve_weighted,shortTimeTest_weighted]
  have H:𝓕 (glideCutoffKernel R hR)=glideCutoffSchwartz R hR:=by unfold glideCutoffKernel;simp
  rw [H]
  simp only [mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul]
  let F:=fun η=> (glidePhase α t η-1)*((shortInverseWeight γ (2*Real.pi*η)):ℂ)*glideCutoffSchwartz R hR η
  have hF:Continuous F:=by
    apply Continuous.mul
    · exact (glidePhase_continuous hα t).sub continuous_const |>.mul (Complex.continuous_ofReal.comp ((shortInverseWeight_continuous γ).comp (by fun_prop)))
    · exact (glideCutoffSchwartz R hR).continuous
  have hSupport:Function.support F⊆Icc (-2*R) (2*R):=by
    intro η hη
    by_contra! hn
    have H':glideCutoffFn R η=0:=by
      by_contra! hh
      exact hn (glideCutoffFn_support hR hh)
    exact hη (by unfold F;rw [glideCutoffSchwartz_apply,H',mul_zero])
  have hInt:Integrable F:=hF.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hSupport)
  simp only [zero_mul,Complex.exp_zero,one_mul]
  change -(RCLike.re (∫η,F η))=_
  rw [←integral_re hInt,←integral_neg]
  change (∫η,-(F η).re)=_
  have HE:(fun η=> -(F η).re)=shortTimeTestDensity α γ R t:=by
    funext η
    unfold F shortTimeTestDensity glidePhase
    rw [glideCutoffSchwartz_apply,glideCutoffFn]
    simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,add_zero,Real.exp_zero,one_mul,mul_one]
    ring
  rw [HE]
  symm;apply intervalIntegral.integral_eq_integral_of_support_subset
  intro η hη
  by_contra! hn
  apply hη
  apply shortTimeTestDensity_support hR
  by_contra! HH
  have H':|η|<2*R:=HH
  exact hn ⟨by linarith [(abs_lt.mp H').1],(abs_lt.mp H').2.le⟩

end
end R532
