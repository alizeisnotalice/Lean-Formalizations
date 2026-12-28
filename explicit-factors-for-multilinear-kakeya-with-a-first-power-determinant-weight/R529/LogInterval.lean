module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section
namespace R529
open Set MeasureTheory Filter intervalIntegral
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

lemma shift_log_integrable (a b c:ℝ):
    IntervalIntegrable (fun t:ℝ=>Real.log (t-c)) volume a b:=by
  have h:= (intervalIntegrable_log' (a:=a-c) (b:=b-c)).comp_sub_right c
  convert h using 1 <;> ring

lemma shift_log_integral (a b c:ℝ):
    (∫ t in a..b,Real.log (t-c))=(b-c)*Real.log (b-c)-(a-c)*Real.log (a-c)-(b-a):=by
  rw [intervalIntegral.integral_comp_sub_right,integral_log]
  ring

lemma scaled_xlogx {s x:ℝ}(hs:0<s)(hx:0≤x):
    x*Real.log s+x-s≤x*Real.log x:=by
  rcases hx.eq_or_lt with he|hx
  · subst x
    simp
    exact hs.le
  · have H:=Real.self_sub_one_le_mul_log (div_nonneg hx.le hs.le)
    rw [Real.log_div hx.ne' hs.ne'] at H
    have Hmul:=mul_le_mul_of_nonneg_right H hs.le
    have he1:(x/s-1)*s=x-s:=by field_simp
    have he2:x/s*(Real.log x-Real.log s)*s=x*(Real.log x-Real.log s):=by field_simp
    rw [he1,he2] at Hmul
    linarith

/-- Uniform lower bound for the ordinary real logarithmic distance. -/
theorem real_root_log_lower {a s:ℝ}(hs:0<s)(c:ℝ):
    s*Real.log s-2*s≤∫ t in a..a+s,Real.log (t-c):=by
  have hab:a≤a+s:=by linarith
  rcases le_or_gt c a with hca|hac
  · have H:(∫ t in a..a+s,Real.log (t-a))≤∫ t in a..a+s,Real.log (t-c):=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab (shift_log_integrable a _ a) (shift_log_integrable a _ c)
      intro t ht
      exact Real.log_le_log (by linarith [ht.1]:0<t-a) (by linarith)
    rw [shift_log_integral] at H
    simp only [add_sub_cancel_left,sub_self,Real.log_zero,mul_zero,sub_zero] at H
    linarith
  rcases le_or_gt (a+s) c with hbc|hcb
  · have H:(∫ t in a..a+s,Real.log (t-(a+s)))≤∫ t in a..a+s,Real.log (t-c):=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab (shift_log_integrable a _ _) (shift_log_integrable a _ _)
      intro t ht
      rw [←Real.log_neg_eq_log (t-(a+s)),←Real.log_neg_eq_log (t-c)]
      exact Real.log_le_log (by linarith [ht.2]:0< -(t-(a+s))) (by linarith)
    rw [shift_log_integral] at H
    have he:a-(a+s) = -s:=by ring
    rw [he,Real.log_neg_eq_log,sub_self,zero_mul] at H
    linarith
  · rw [shift_log_integral,←Real.log_neg_eq_log (a-c)]
    have hx:0≤a+s-c:=by linarith
    have hy:0≤c-a:=by linarith
    have h1:=scaled_xlogx hs hx
    have h2:=scaled_xlogx hs hy
    rw [show -(a-c)=c-a by ring]
    nlinarith

lemma complex_root_log_integrable (a b:ℝ)(z:ℂ):
    IntervalIntegrable (fun t:ℝ=>Real.log ‖(t:ℂ)-z‖) volume a b:=by
  by_cases hz:z.im=0
  · have hZ:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hz]
    have h:=shift_log_integrable a b z.re
    have he (t:ℝ):Real.log ‖(t:ℂ)-z‖=Real.log (t-z.re):=by
      have hEq:(t:ℂ)-z=((t-z.re:ℝ):ℂ):=by rw [Complex.ofReal_sub,←hZ]
      rw [hEq,Complex.norm_real,Real.norm_eq_abs,Real.log_abs]
    simp_rw [he]
    exact h
  · apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Real.continuousAt_log ?_).comp
    · exact (Complex.continuous_ofReal.sub continuous_const).norm.continuousAt
    intro hh
    have h0:((t:ℂ)-z)=0:=norm_eq_zero.mp hh
    have he:=congrArg Complex.im h0
    simpa [hz] using he

lemma root_log_re_le {t:ℝ}(z:ℂ)(ht:t≠z.re):
    Real.log (t-z.re)≤Real.log ‖(t:ℂ)-z‖:=by
  rw [←Real.log_abs (t-z.re)]
  apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr ht))
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((t:ℂ)-z)

theorem complex_root_log_lower {a s:ℝ}(hs:0<s)(z:ℂ):
    s*Real.log s-2*s≤∫ t in a..a+s,Real.log ‖(t:ℂ)-z‖:=by
  apply (real_root_log_lower hs z.re).trans
  apply intervalIntegral.integral_mono_ae (by linarith: a≤a+s) (shift_log_integrable a _ _) (complex_root_log_integrable a _ z)
  filter_upwards [Measure.ae_ne (volume:Measure ℝ) z.re] with t ht
  exact root_log_re_le z ht

/-- The coefficient-oriented single-root bound on an interval inside [-R,R]. -/
theorem complex_root_log_coeff {a s R:ℝ}(hs:0<s)(hR:0≤R)
    (ha:-R≤a)(hb:a+s≤R)(z:ℂ):
    s*(Real.log (1+‖z‖)-Real.log (6*Real.exp 2*(1+R+s)/s))≤
      ∫ t in a..a+s,Real.log ‖(t:ℂ)-z‖:=by
  let L:=1+R+s
  have hL:0<L:=by dsimp [L];linarith
  have hL_s:s≤L:=by dsimp [L];linarith
  have hC:0<6*Real.exp 2*L/s:=by positivity
  by_cases hz:‖z‖≤2*(1+R)
  · apply le_trans _ (complex_root_log_lower hs z)
    have hbnd:1+‖z‖≤6*L:=by dsimp [L];linarith
    have hlog:=Real.log_le_log (by positivity:0<1+‖z‖) hbnd
    change s*(Real.log (1+‖z‖)-Real.log (6*Real.exp 2*L/s))≤_
    rw [Real.log_div (by positivity) hs.ne',Real.log_mul (by positivity) hL.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] 
    rw [Real.log_mul (by norm_num) hL.ne'] at hlog
    nlinarith
  · have hbig:2*(1+R)<‖z‖:=lt_of_not_ge hz
    have hpoint (t:ℝ)(ht:t∈Icc a (a+s)): (1+‖z‖)/3≤‖(t:ℂ)-z‖:=by
      have htr:|t|≤R:=abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩
      have hdiff:=norm_sub_rev ((t:ℂ)) z
      have htri:=norm_sub_norm_le z (t:ℂ)
      rw [←hdiff,Complex.norm_real,Real.norm_eq_abs] at htri
      linarith
    have hInteg:(∫ t in a..a+s,Real.log ((1+‖z‖)/3))≤∫ t in a..a+s,Real.log ‖(t:ℂ)-z‖:=by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (complex_root_log_integrable a _ z)
      intro t ht
      exact Real.log_le_log (by positivity) (hpoint t ht)
    refine le_trans ?_ hInteg
    rw [intervalIntegral.integral_const]
    simp only [add_sub_cancel_left,smul_eq_mul]
    rw [Real.log_div (by positivity) (by norm_num: (3:ℝ)≠0)]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have h3:3≤6*Real.exp 2*L/s:=by
      apply (le_div_iff₀ hs).mpr
      have hE:1≤Real.exp 2:=Real.one_le_exp (by norm_num)
      nlinarith
    have hlog:=Real.log_le_log (by norm_num:0<(3:ℝ)) h3
    change Real.log (1+‖z‖)-Real.log (6*Real.exp 2*L/s)≤_
    linarith

end
end R529
