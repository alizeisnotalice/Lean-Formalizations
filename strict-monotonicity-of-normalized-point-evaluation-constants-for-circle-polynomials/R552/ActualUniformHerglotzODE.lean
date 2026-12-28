module
public import R552.ActualUniformMonotonicity
public import R552.ActualToothIntegrationByParts
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate Interval

def uniformComplexWeight (p : ℝ) (z : ℂ) : ℝ := (‖1-z‖/2)^p

def uniformHerglotz (p : ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => herglotzRieszKernel 0 w z*(uniformComplexWeight p z:ℂ)) 0 1

theorem uniformComplexWeight_continuous {p : ℝ} (hp : 0<p) :
    Continuous (uniformComplexWeight p) :=
  (((continuous_const.sub continuous_id).norm).div_const _).rpow_const (fun _ => Or.inr hp.le)

theorem uniformHerglotz_hasDerivAt {p : ℝ} (hp : 0<p) {w : ℂ} (hw : ‖w‖<1) :
    HasDerivAt (uniformHerglotz p)
      (Real.circleAverage (fun z => toothKernelDerivative w z*(uniformComplexWeight p z:ℂ)) 0 1) w := by
  have hint : CircleIntegrable (fun z => (uniformComplexWeight p z:ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp (uniformComplexWeight_continuous hp)).continuousOn.circleIntegrable (by norm_num)
  have hw' : w∉Metric.sphere 0 |(1:ℝ)| := by simp [Metric.mem_sphere,dist_zero_right,ne_of_lt hw]
  unfold uniformHerglotz toothKernelDerivative
  simpa only [smul_eq_mul,sub_zero] using
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hint hw'

def uniformAngularValue (p : ℝ) (t : ℝ) : ℂ :=
    uniformComplexWeight p (Complex.exp ((t:ℂ)*Complex.I))

def uniformAngularDerivative (p : ℝ) (t : ℝ) : ℂ :=
    Complex.I*((p:ℝ):ℂ)/2*toothKernel 1 (Complex.exp ((t:ℂ)*Complex.I))*uniformAngularValue p t

theorem uniformAngularDerivative_formula {p : ℝ} (hp : 1<p) (t : ℝ) :
    uniformAngularDerivative p t=
      (powerVariation p (1-Complex.exp ((t:ℂ)*Complex.I))
        (-Complex.I*Complex.exp ((t:ℂ)*Complex.I))/2^p:ℝ) := by
  let z := Complex.exp ((t:ℂ)*Complex.I)
  have hz : ‖z‖=1 := angularKernel_exp_unit t
  by_cases h : z=1
  · simp [uniformAngularDerivative,uniformAngularValue,uniformComplexWeight,z,h,powerVariation,
      Real.zero_rpow (by linarith : p≠0)]
  have hn : 0<‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hsq : ‖1-z‖^2=2*(1-z.re) := by
    have H : z.re^2+z.im^2=1 := by simpa [pow_two,Complex.normSq_apply] using (show Complex.normSq z=1 by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    nlinarith
  have hii : inner ℝ (1-z) (-Complex.I*z)=z.im := by
    rw [Complex.inner]
    have H : z.re^2+z.im^2=1 := by simpa [pow_two,Complex.normSq_apply] using (show Complex.normSq z=1 by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
      Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    ring
  have hpw : ‖1-z‖^p=‖1-z‖^(p-2)*‖1-z‖^2 := by rw [←Real.rpow_natCast,←Real.rpow_add hn]; congr 1; norm_num
  unfold uniformAngularDerivative uniformAngularValue uniformComplexWeight powerVariation
  change Complex.I*((p:ℝ):ℂ)/2*toothKernel 1 z*((‖1-z‖/2)^p:ℝ)=_
  rw [Real.div_rpow (norm_nonneg _) (by norm_num),hpw,hsq,hii]
  push_cast
  have hK := toothKernel_one_weight hz
  rw [show Complex.I*(p:ℂ)/2*toothKernel 1 z*
      ((‖1-z‖^(p-2):ℝ)*(2*(1-(z.re:ℂ)))/((2:ℝ)^p:ℝ))=
      ((p:ℂ)*(‖1-z‖^(p-2):ℝ))/(2^p:ℝ)*(Complex.I*toothKernel 1 z*(1-(z.re:ℂ))) by ring,hK]
  ring

theorem uniformAngular_hasDerivAt {p : ℝ} (hp : 1<p) (t : ℝ) :
    HasDerivAt (uniformAngularValue p) (uniformAngularDerivative p t) t := by
  have hlin := (hasDerivAt_const t (1:ℂ)).sub (angularExp_hasDerivAt t)
  have h := (hasFDerivAt_norm_rpow _ hp).comp_hasDerivAt t hlin
  have H := (h.div_const (2^p)).ofReal_comp
  convert H using 1
  · funext s
    change (((‖1-Complex.exp ((s:ℂ)*Complex.I)‖/2)^p:ℝ):ℂ) = _
    rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]
    rfl
  · rw [uniformAngularDerivative_formula hp]
    simp [powerVariation,mul_assoc]
    ring

theorem uniformAngularDerivative_continuous {p : ℝ} (hp : 1<p) :
    Continuous (uniformAngularDerivative p) := by
  have he : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h : uniformAngularDerivative p = fun (t : ℝ) => ((powerVariation p (1-Complex.exp ((t:ℂ)*Complex.I)) (-Complex.I*Complex.exp ((t:ℂ)*Complex.I))/2^p:ℝ):ℂ) := funext (uniformAngularDerivative_formula hp)
  rw [h]
  exact Complex.continuous_ofReal.comp (((powerVariation_continuous hp).comp
    ((continuous_const.sub he).prodMk (continuous_const.mul he))).div_const _)

theorem actual_uniform_Herglotz_ibp {p : ℝ} (hp : 1<p) {w : ℂ} (hw : ‖w‖<1) :
    w*deriv (uniformHerglotz p) w=(p/2:ℝ)*
      Real.circleAverage (fun z => toothKernel w z*toothKernel 1 z*(uniformComplexWeight p z:ℂ)) 0 1 := by
  let A := angularKernel w
  let B := uniformAngularValue p
  let DA (t : ℝ) := -Complex.I*w*toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))
  let DB := uniformAngularDerivative p
  have hA : Continuous A := angularKernel_continuous hw
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun t => (uniformAngular_hasDerivAt hp t).continuousAt
  have hDA : Continuous DA := angularKernel_derivative_continuous hw
  have hDB : Continuous DB := uniformAngularDerivative_continuous hp
  have hd (t : ℝ) : HasDerivAt (fun t => A t*B t) (DA t*B t+A t*DB t) t := by
    exact (angularKernel_hasDerivAt hw t).mul (uniformAngular_hasDerivAt hp t)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (((hDA.mul hB).add (hA.mul hDB)).intervalIntegrable 0 (2*Real.pi))
  have hperiod : A (2*Real.pi)*B (2*Real.pi)=A 0*B 0 := by
    unfold A B angularKernel uniformAngularValue
    have h1 : Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 := by
      push_cast
      simpa [mul_assoc,mul_comm,mul_left_comm] using Complex.exp_two_pi_mul_I
    simp [h1]
  have hi₁ : IntervalIntegrable (fun t => DA t*B t) volume 0 (2*Real.pi) := (hDA.mul hB).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t => A t*DB t) volume 0 (2*Real.pi) := (hA.mul hDB).intervalIntegrable _ _
  rw [hperiod,sub_self,intervalIntegral.integral_add hi₁ hi₂] at hI
  have he1 (t : ℝ) : DA t*B t=(-Complex.I*w)*(toothKernelDerivative w (Complex.exp ((t:ℂ)*Complex.I))*
      (uniformComplexWeight p (Complex.exp ((t:ℂ)*Complex.I)):ℂ)) := by unfold DA B uniformAngularValue; ring
  have he2 (t : ℝ) : A t*DB t=(Complex.I*(p:ℂ)/2)*(toothKernel w (Complex.exp ((t:ℂ)*Complex.I))*
      toothKernel 1 (Complex.exp ((t:ℂ)*Complex.I))*(uniformComplexWeight p (Complex.exp ((t:ℂ)*Complex.I)):ℂ)) := by
    unfold A DB angularKernel uniformAngularDerivative uniformAngularValue
    ring
  simp_rw [he1,he2] at hI
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  rw [(uniformHerglotz_hasDerivAt (by linarith : 0<p) hw).deriv]
  simp only [Real.circleAverage_def,circleMap,Complex.ofReal_one,one_mul,zero_add,Complex.real_smul]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [Complex.ofReal_div,Complex.ofReal_ofNat]
  
  linear_combination -(((2*Real.pi)⁻¹:ℝ):ℂ)*hI
end R552
