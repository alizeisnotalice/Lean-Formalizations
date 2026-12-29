module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import R532.ActualOscillationFirst

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

def glideRecurrenceTest (z:ℝ):ℝ:=Real.smoothTransition (4*Real.cos z-3)

theorem glideRecurrenceTest_bounds (z:ℝ):0≤glideRecurrenceTest z ∧ glideRecurrenceTest z≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem glideRecurrenceTest_support {z:ℝ}(hz:0<glideRecurrenceTest z):3/4<Real.cos z:=by
  by_contra! h
  unfold glideRecurrenceTest at hz
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at hz
  exact lt_irrefl _ hz

theorem glideRecurrenceTest_periodic:Function.Periodic glideRecurrenceTest (2*Real.pi):=by
  intro x;unfold glideRecurrenceTest;rw [Real.cos_add_two_pi]

theorem glideRecurrenceTest_smooth:ContDiff ℝ (⊤:ℕ∞) glideRecurrenceTest:=by
  unfold glideRecurrenceTest
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

def glideRecurrenceMean:ℝ:=(2*Real.pi)⁻¹*(∫x in 0..2*Real.pi,glideRecurrenceTest x)

theorem glideRecurrenceMean_pos:0<glideRecurrenceMean:=by
  unfold glideRecurrenceMean
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) glideRecurrenceTest_smooth.continuous.continuousOn (fun x _=>(glideRecurrenceTest_bounds x).1) ?_)
  refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
  norm_num [glideRecurrenceTest]

theorem glideRecurrenceMean_le_one:glideRecurrenceMean≤1:=by
  have H:∫x in (0:ℝ)..2*Real.pi,glideRecurrenceTest x ≤ ∫_x in (0:ℝ)..2*Real.pi,(1:ℝ):=
    intervalIntegral.integral_mono_on (by positivity) (glideRecurrenceTest_smooth.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _=>(glideRecurrenceTest_bounds x).2)
  unfold glideRecurrenceMean
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at H
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

def glidePeriodicCoeff (f:ℝ→ℂ)(k:ℤ):ℂ:=
  ((2*Real.pi)⁻¹:ℝ) • ∫x in 0..2*Real.pi, f x*actualPhaseExp (fun t=>-(k:ℝ)*t) x

theorem glidePeriodicCoeff_periodic_deriv {f:ℝ→ℂ}(hf:Function.Periodic f (2*Real.pi)):
    Function.Periodic (deriv f) (2*Real.pi):=by
  intro x
  have h: (fun t=>f (t+2*Real.pi))=f:=funext hf
  rw [← deriv_comp_add_const, h]

theorem glidePeriodicCoeff_derivative (f:ℝ→ℂ)
    (hf:ContDiff ℝ 1 f)(hp:Function.Periodic f (2*Real.pi))(k:ℤ):
    glidePeriodicCoeff (deriv f) k=(k:ℂ)*Complex.I*glidePeriodicCoeff f k:=by
  let E:=actualPhaseExp (fun t=>-(k:ℝ)*t)
  have hE:Continuous E:=continuousOn_univ.mp (actualPhaseExp_continuousOn (E:=univ) (by fun_prop))
  have hD(x:ℝ):HasDerivAt E ((-(k:ℂ))*Complex.I*E x) x:=by
    have H:=actualPhaseExp_hasDeriv (f:=fun t=>-(k:ℝ)*t) (u:=-(k:ℝ)) (x:=x) (by simpa using (hasDerivAt_id x).const_mul (-(k:ℝ)))
    simpa only [E,Complex.ofReal_neg,Complex.ofReal_intCast] using H
  have hEnd:E (2*Real.pi)=1:=by
    unfold E actualPhaseExp
    push_cast
    rw [show -(k:ℂ)*(2*Real.pi)*Complex.I= (-(k:ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast;ring]
    simpa only [Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-k)
  have hZero:E 0=1:=by simp [E,actualPhaseExp]
  have hIBP:∫x in (0:ℝ)..2*Real.pi,f x*((-(k:ℂ))*Complex.I*E x)=
      f (2*Real.pi)*E (2*Real.pi)-f 0*E 0-(∫x in (0:ℝ)..2*Real.pi,deriv f x*E x):=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · exact hf.continuous.continuousOn
    · exact hE.continuousOn
    · intro x hx;exact (hf.differentiable (by norm_num) x).hasDerivAt
    · intro x hx;exact hD x
    · exact (hf.continuous_deriv (by norm_num)).intervalIntegrable _ _
    · exact (continuous_const.mul hE).intervalIntegrable _ _
  rw [hEnd,hZero,show f (2*Real.pi)=f 0 by simpa only [zero_add] using hp 0,mul_one,sub_self,zero_sub] at hIBP
  have hEq:(∫x in (0:ℝ)..2*Real.pi,f x*((-(k:ℂ))*Complex.I*E x))=
      (-(k:ℂ))*Complex.I*(∫x in (0:ℝ)..2*Real.pi,f x*E x):=by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx;ring
  rw [hEq] at hIBP
  unfold glidePeriodicCoeff
  change ((2*Real.pi)⁻¹:ℝ) • (∫x in (0:ℝ)..2*Real.pi,deriv f x*E x)=
    (k:ℂ)*Complex.I*(((2*Real.pi)⁻¹:ℝ) • (∫x in (0:ℝ)..2*Real.pi,f x*E x))
  have he:(∫x in (0:ℝ)..2*Real.pi,deriv f x*E x)=(k:ℂ)*Complex.I*(∫x in (0:ℝ)..2*Real.pi,f x*E x):=by linear_combination hIBP
  rw [he]
  simp only [Complex.real_smul]
  ring

end
end R532
