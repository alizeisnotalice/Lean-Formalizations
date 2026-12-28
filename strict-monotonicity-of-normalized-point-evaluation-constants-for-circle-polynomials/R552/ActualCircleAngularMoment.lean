module
public import R552.ActualCircleGeometry
public import R552.ActualCircleMomentIdentity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

theorem actual_angularMoment {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    let P := coeffPolynomial (normalizedExtremizer n p)
    let f := angularPower p P
    (1+(n:ℝ)*p/2)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*f t)=
      ∫ t in 0..2*Real.pi,f t := by
  let a := normalizedExtremizer n p
  let P := coeffPolynomial a
  let f := angularPower p P
  let B := sineVariationPoly n P
  let b : CircleCoeff n := fun i => B.coeff i
  have hbdeg : B.natDegree≤n := sineVariationPoly_degree hn (coeffPolynomial_degree a)
  have hbP : coeffPolynomial b=B := coeffPolynomial_recover B hbdeg
  have hb1 : coeffEval b 1=0 := by rw [←coeffPolynomial_eval,hbP]; exact sineVariationPoly_eval_one n P
  obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
  have hs := actual_point_stationarity p.2 a b ha hb1 hm
  let g (x : CirclePoint) := powerVariation p (coeffBoundary a x) (coeffBoundary b x)
  change (∫ x,g x ∂circleProbability)=0 at hs
  rw [circleProbability,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) 0,
    zero_add] at hs
  have hs' : (∫ t in 0..2*Real.pi,g (t:CirclePoint))=0 := by
    simpa [smul_eq_mul,mul_eq_zero,inv_eq_zero,(show 2*Real.pi≠0 by positivity)] using hs
  let v (t : ℝ) := powerVariation p (P.eval (Complex.exp ((t:ℂ)*Complex.I)))
    (Complex.I*Complex.exp ((t:ℂ)*Complex.I)*P.derivative.eval (Complex.exp ((t:ℂ)*Complex.I)))
  have hd (t : ℝ) : HasDerivAt f (v t) t := angularPower_deriv p.2 P t
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hv : Continuous v := by
    have hExp : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact (powerVariation_continuous p.2).comp ((P.continuous.comp hExp).prodMk
      ((continuous_const.mul hExp).mul (P.derivative.continuous.comp hExp)))
  have hg (t : ℝ) : g (t:CirclePoint)=2*Real.sin t*v t+(p*(n:ℝ))*(1-Real.cos t)*f t := by
    unfold g coeffBoundary
    rw [←coeffPolynomial_eval,←coeffPolynomial_eval,hbP,circle_toCircle_real]
    exact powerVariation_sine_algebra p.2 n P t
  have hi : (∫ t in 0..2*Real.pi, Real.sin t*v t)=
      -(∫ t in 0..2*Real.pi,Real.cos t*f t) := by
    have hD (t : ℝ) : HasDerivAt (fun t => Real.sin t*f t)
      (Real.cos t*f t+Real.sin t*v t) t := by
      convert (Real.hasDerivAt_sin t).mul (hd t) using 1 <;> ring
    have hi₁ : IntervalIntegrable (fun t => Real.cos t*f t) volume 0 (2*Real.pi) := (Real.continuous_cos.mul hf).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun t => Real.sin t*v t) volume 0 (2*Real.pi) := (Real.continuous_sin.mul hv).intervalIntegrable _ _
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hD t) (hi₁.add hi₂)
    rw [intervalIntegral.integral_add hi₁ hi₂] at hI
    have hz : Real.sin (2*Real.pi)=0 := by exact Real.sin_two_pi
    rw [hz,Real.sin_zero,zero_mul,zero_mul,sub_self] at hI
    linarith
  have hfW : Continuous (fun t => (1-Real.cos t)*f t) :=
    (continuous_const.sub Real.continuous_cos).mul hf
  have hEq : (∫ t in 0..2*Real.pi,2*Real.sin t*v t)+
      p*(n:ℝ)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*f t)=0 := by
    simp_rw [hg] at hs'
    have hi₁ : IntervalIntegrable (fun t => 2*Real.sin t*v t) volume 0 (2*Real.pi) := ((continuous_const.mul Real.continuous_sin).mul hv).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun t => p*(n:ℝ)*(1-Real.cos t)*f t) volume 0 (2*Real.pi) := ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul hf).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi₁ hi₂] at hs'
    rw [←intervalIntegral.integral_const_mul]
    convert hs' using 1 <;> ring_nf
  have hEq' : 2*(∫ t in 0..2*Real.pi, Real.sin t*v t)+
      p*(n:ℝ)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*f t)=0 := by
    rw [←intervalIntegral.integral_const_mul]
    convert hEq using 1 <;> ring_nf
  rw [hi] at hEq'
  have hsplit : (∫ t in 0..2*Real.pi,(1-Real.cos t)*f t)=
      (∫ t in 0..2*Real.pi,f t)-(∫ t in 0..2*Real.pi,Real.cos t*f t) := by
    simp_rw [sub_mul,one_mul]
    exact intervalIntegral.integral_sub (hf.intervalIntegrable _ _) ((Real.continuous_cos.mul hf).intervalIntegrable _ _)
  change (1+(n:ℝ)*p/2)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*f t)=_
  rw [hsplit] at hEq' ⊢
  linarith

end R552
