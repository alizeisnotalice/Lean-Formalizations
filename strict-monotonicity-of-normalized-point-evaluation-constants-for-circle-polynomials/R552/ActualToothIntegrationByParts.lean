module
public import R552.ActualToothAngularDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

def toothKernelDerivative (w z : ℂ) : ℂ := 2*z/(z-w)^2

theorem diskToothHerglotz_hasDerivAt {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    HasDerivAt (diskToothHerglotz n p)
      (Real.circleAverage (fun z => toothKernelDerivative w z*(toothWeight n p z:ℂ)) 0 1) w := by
  have hcont : Continuous (fun z => (toothWeight n p z:ℂ)) :=
    Complex.continuous_ofReal.comp (toothWeight_continuous n p)
  have hint : CircleIntegrable (fun z => (toothWeight n p z:ℂ)) 0 1 :=
    hcont.continuousOn.circleIntegrable (by norm_num)
  have hw' : w∉Metric.sphere 0 |(1:ℝ)| := by simp [Metric.mem_sphere,dist_zero_right,ne_of_lt hw]
  unfold diskToothHerglotz toothKernelDerivative
  simpa only [smul_eq_mul,sub_zero] using
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hint hw'

def angularKernel (w : ℂ) (t : ℝ) : ℂ := toothKernel w (Complex.exp ((t:ℂ)*Complex.I))

theorem angularKernel_exp_unit (t : ℝ) : ‖Complex.exp ((t:ℂ)*Complex.I)‖=1 := by
  simp [Complex.norm_exp]

theorem angularKernel_den {w : ℂ} (hw : ‖w‖<1) (t : ℝ) :
    Complex.exp ((t:ℂ)*Complex.I)-w≠0 := by
  intro h
  have h' := congrArg norm (sub_eq_zero.mp h)
  rw [angularKernel_exp_unit] at h'
  linarith

theorem angularExp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*Complex.I))
      (Complex.I*Complex.exp ((t:ℂ)*Complex.I)) t := by
  have h := (Complex.hasDerivAt_exp ((t:ℂ)*Complex.I)).comp (t:ℂ)
    ((hasDerivAt_id' (t:ℂ)).mul_const Complex.I)
  simpa [mul_comm] using h.comp_ofReal

theorem angularKernel_hasDerivAt {w : ℂ} (hw : ‖w‖<1) (t : ℝ) :
    HasDerivAt (angularKernel w)
      (-Complex.I*w*toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))) t := by
  let z := Complex.exp ((t:ℂ)*Complex.I)
  have he := angularExp_hasDerivAt t
  have h := (he.add_const w).div (he.sub_const w) (angularKernel_den hw t)
  convert h using 1
  · rfl
  · unfold toothKernelDerivative
    ring

theorem angularKernel_continuous {w : ℂ} (hw : ‖w‖<1) : Continuous (angularKernel w) :=
    continuous_iff_continuousAt.mpr fun t => (angularKernel_hasDerivAt hw t).continuousAt

theorem angularKernel_derivative_continuous {w : ℂ} (hw : ‖w‖<1) :
    Continuous (fun t : ℝ => -Complex.I*w*toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))) := by
  let z (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
  have hZ : Continuous z := continuous_iff_continuousAt.mpr fun t => (angularExp_hasDerivAt t).continuousAt
  unfold toothKernelDerivative
  exact continuous_const.mul ((continuous_const.mul hZ).div ((hZ.sub continuous_const).pow 2)
    (fun t => pow_ne_zero _ (angularKernel_den hw t)))

theorem actual_tooth_integration_by_parts {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    w*deriv (diskToothHerglotz n p) w=
      Real.circleAverage (fun z => toothKernel w z*toothAngularCoeff n p z*(toothWeight n p z:ℂ)) 0 1 := by
  let A := angularKernel w
  let B := angularToothValue n p
  let DA (t : ℝ) := -Complex.I*w*toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))
  let DB := angularToothDerivative n p
  have hA : Continuous A := angularKernel_continuous hw
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun t => (angularTooth_hasDerivAt n p t).continuousAt
  have hDA : Continuous DA := angularKernel_derivative_continuous hw
  have hDB : Continuous DB := angularToothDerivative_continuous n p
  have hd (t : ℝ) : HasDerivAt (fun t => A t*B t) (DA t*B t+A t*DB t) t := by
    exact (angularKernel_hasDerivAt hw t).mul (angularTooth_hasDerivAt n p t)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (((hDA.mul hB).add (hA.mul hDB)).intervalIntegrable 0 (2*Real.pi))
  have hperiod : A (2*Real.pi)*B (2*Real.pi)=A 0*B 0 := by
    unfold A B angularKernel angularToothValue
    have h1 : Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 := by
      rw [Complex.ofReal_mul,Complex.ofReal_ofNat,show 2*(Real.pi:ℂ)*Complex.I=2*Real.pi*Complex.I by ring]
      simpa [mul_assoc,mul_comm,mul_left_comm] using Complex.exp_two_pi_mul_I
    simp [h1]
  have hi₁ : IntervalIntegrable (fun t => DA t*B t) volume 0 (2*Real.pi) := (hDA.mul hB).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t => A t*DB t) volume 0 (2*Real.pi) := (hA.mul hDB).intervalIntegrable _ _
  rw [hperiod,sub_self,intervalIntegral.integral_add hi₁ hi₂] at hI
  have he1 (t : ℝ) : DA t*B t=(-Complex.I*w)*(toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))*
      (toothWeight n p (Complex.exp ((t:ℂ)*Complex.I)):ℂ)) := by unfold DA B angularToothValue; ring
  have he2 (t : ℝ) : A t*DB t=Complex.I*(toothKernel w (Complex.exp ((t:ℂ)*Complex.I))*
      toothAngularCoeff n p (Complex.exp ((t:ℂ)*Complex.I))*(toothWeight n p (Complex.exp ((t:ℂ)*Complex.I)):ℂ)) := by
    unfold A DB angularKernel angularToothDerivative angularToothValue
    ring
  simp_rw [he1,he2] at hI
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  rw [(diskToothHerglotz_hasDerivAt p hw).deriv]
  simp only [Real.circleAverage_def,circleMap,Complex.ofReal_one,one_mul,zero_add,Complex.real_smul]
  have hcancel : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hcancel
  linear_combination -(((2*Real.pi)⁻¹:ℝ):ℂ)*hI

end R552
