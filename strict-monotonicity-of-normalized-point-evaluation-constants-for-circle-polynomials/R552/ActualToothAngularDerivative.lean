module
public import R552.ActualCircleWeightDerivative
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

def toothAngularCoeff (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
  toothKernel 1 z+((p:ℝ):ℂ)/2*∑ w∈(extremalPolynomial n p).roots.toFinset,toothKernel w z

theorem toothKernel_one_weight {z : ℂ} (hz : ‖z‖=1) :
    Complex.I*toothKernel 1 z*(1-(z.re:ℂ))=(z.im:ℂ) := by
  by_cases h : z=1
  · simp [h,toothKernel]
  have he := toothKernel_weight_identity (s:=(1:ℂ)) norm_one hz h
  simp only [Complex.one_re,Complex.ofReal_one,sub_self,zero_mul,Complex.one_im,Complex.ofReal_zero,add_zero,zero_sub] at he
  calc Complex.I*toothKernel 1 z*(1-(z.re:ℂ))=Complex.I*((1-(z.re:ℂ))*toothKernel 1 z) := by ring
    _=_ := by rw [he]; ring_nf; simp [Complex.I_sq]

def angularToothValue (n : ℕ) (p : StrictExponent) (t : ℝ) : ℂ :=
  (toothWeight n p (Complex.exp ((t:ℂ)*Complex.I)):ℂ)

def angularToothDerivative (n : ℕ) (p : StrictExponent) (t : ℝ) : ℂ :=
  Complex.I*toothAngularCoeff n p (Complex.exp ((t:ℂ)*Complex.I))*angularToothValue n p t

theorem angularToothValue_eq (n : ℕ) (p : StrictExponent) (t : ℝ) :
    angularToothValue n p t=
      ((1-Real.cos t)*angularPower p (extremalPolynomial n p) t/circleMinimum n p:ℝ) := by
  unfold angularToothValue toothWeight normalizedExtremalWeight angularPower
  simp [Complex.exp_mul_I,Complex.add_re,Complex.mul_re]
  ring

theorem angularToothDerivative_formula (n : ℕ) (p : StrictExponent) (t : ℝ) :
    let z := Complex.exp ((t:ℂ)*Complex.I)
    let P := extremalPolynomial n p
    angularToothDerivative n p t=
      ((Real.sin t*angularPower p P t+(1-Real.cos t)*
        powerVariation p (P.eval z) (Complex.I*z*P.derivative.eval z))/circleMinimum n p : ℝ) := by
  dsimp only
  let z := Complex.exp ((t:ℂ)*Complex.I)
  let P := extremalPolynomial n p
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp]
  have hre : z.re=Real.cos t := by simp [z,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  have him : z.im=Real.sin t := by simp [z,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  unfold angularToothDerivative
  rw [angularToothValue_eq]
  unfold toothAngularCoeff
  have h := actual_extremal_angular_deriv_complex (n:=n) p t
  dsimp at h
  change _=(((Real.sin t*angularPower p P t+(1-Real.cos t)*
        powerVariation p (P.eval z) (Complex.I*z*P.derivative.eval z))/circleMinimum n p : ℝ):ℂ)
  push_cast
  rw [h]
  have hs := toothKernel_one_weight hz
  rw [hre,him] at hs
  calc _=(Complex.I*toothKernel 1 z*(1-(Real.cos t:ℂ)))*(angularPower p P t:ℂ)/
    circleMinimum n p+(1-(Real.cos t:ℂ))*(Complex.I*((p:ℝ):ℂ)/2*
      (angularPower p P t:ℂ)*∑ w∈P.roots.toFinset,toothKernel w z)/circleMinimum n p := by simp only [P,z,Complex.ofReal_cos,Complex.ofReal_sin]; ring
    _=_ := by rw [hs]; simp only [P,z,Complex.ofReal_cos,Complex.ofReal_sin]; ring

theorem angularTooth_hasDerivAt (n : ℕ) (p : StrictExponent) (t : ℝ) :
    HasDerivAt (angularToothValue n p) (angularToothDerivative n p t) t := by
  let P := extremalPolynomial n p
  have hF := angularPower_deriv p.2 P t
  have hCos := (hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)
  have hD := ((hCos.mul hF).div_const (circleMinimum n p)).ofReal_comp
  convert hD using 1
  · funext u; rw [angularToothValue_eq]; rfl
  · rw [angularToothDerivative_formula]
    simp [P,Pi.sub_apply,Pi.mul_apply]

theorem angularToothDerivative_continuous (n : ℕ) (p : StrictExponent) :
    Continuous (angularToothDerivative n p) := by
  let P := extremalPolynomial n p
  have he : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hf : Continuous (angularPower p P) :=
    continuous_iff_continuousAt.mpr fun t => (angularPower_deriv p.2 P t).continuousAt
  have hv : Continuous (fun t : ℝ => powerVariation p (P.eval (Complex.exp ((t:ℂ)*Complex.I)))
    (Complex.I*Complex.exp ((t:ℂ)*Complex.I)*P.derivative.eval (Complex.exp ((t:ℂ)*Complex.I)))) :=
    (powerVariation_continuous p.2).comp ((P.continuous.comp he).prodMk
      ((continuous_const.mul he).mul (P.derivative.continuous.comp he)))
  have heq (t : ℝ) : angularToothDerivative n p t = ((Real.sin t*angularPower p P t+(1-Real.cos t)*
    powerVariation p (P.eval (Complex.exp ((t:ℂ)*Complex.I)))
      (Complex.I*Complex.exp ((t:ℂ)*Complex.I)*P.derivative.eval (Complex.exp ((t:ℂ)*Complex.I))))/circleMinimum n p:ℝ) := angularToothDerivative_formula n p t
  rw [funext heq]
  exact Complex.continuous_ofReal.comp (((Real.continuous_sin.mul hf).add
    ((continuous_const.sub Real.continuous_cos).mul hv)).div_const _)

end R552
