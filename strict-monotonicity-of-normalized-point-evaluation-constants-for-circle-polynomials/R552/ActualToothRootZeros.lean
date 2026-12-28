module
public import R552.ActualToothCauchyAlgebra
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_root_density_zero {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) {t : CirclePoint} (ht : (AddCircle.toCircle t:ℂ)=s) :
    extremalDensity n p t=0 := by
  unfold extremalDensity coeffBoundary
  rw [←coeffPolynomial_eval,show coeffPolynomial (normalizedExtremizer n p)=extremalPolynomial n p from rfl,ht]
  rw [show (extremalPolynomial n p).eval s=0 from (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hs]
  simp [Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]

theorem actual_rootHerglotz_weighted_point {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) (t : CirclePoint) :
    (extremalDensity n p t:ℂ)*toothKernel s (AddCircle.toCircle t:ℂ)=
      (extremalDensity n p t:ℂ)+2*s*rootCauchyDensity n p s t := by
  let z : ℂ := AddCircle.toCircle t
  change (extremalDensity n p t:ℂ)*toothKernel s z=_
  by_cases hz : z=s
  · rw [actual_root_density_zero p hs hz]
    simp [rootCauchyDensity,actual_root_density_zero p hs hz]
  · unfold toothKernel rootCauchyDensity
    change (extremalDensity n p t:ℂ)*((z+s)/(z-s))=
      (extremalDensity n p t:ℂ)+2*s*((extremalDensity n p t:ℂ)/(z-s))
    field_simp [sub_ne_zero.mpr hz]
    ring

theorem actual_rootHerglotz_weighted_integrable {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) :
    Integrable (fun t : CirclePoint => (extremalDensity n p t:ℂ)*toothKernel s (AddCircle.toCircle t:ℂ))
      circleProbability := by
  simp_rw [actual_rootHerglotz_weighted_point p hs]
  exact ((actual_extremalDensity_integrable n p).ofReal).add
    ((actual_rootCauchy_integrable p hs).const_mul _)

theorem actual_rootHerglotz_weighted_integral {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) :
    (∫ t : CirclePoint,(extremalDensity n p t:ℂ)*toothKernel s (AddCircle.toCircle t:ℂ) ∂circleProbability)=
      (circleMinimum n p:ℂ)*toothKernel s 1 := by
  simp_rw [actual_rootHerglotz_weighted_point p hs]
  have h₁ : Integrable (fun t => (extremalDensity n p t:ℂ)) circleProbability := (actual_extremalDensity_integrable n p).ofReal
  have h₂ : Integrable (fun t => 2*s*rootCauchyDensity n p s t) circleProbability := (actual_rootCauchy_integrable p hs).const_mul _
  rw [integral_add h₁ h₂,integral_const_mul,
    integral_complex_ofReal,actual_extremalDensity_integral,actual_rootCauchy_identity p hs]
  unfold toothKernel
  field_simp [sub_ne_zero.mpr (actual_extremal_root_property p hs).2.symm]
  ring

theorem actual_tooth_root_zero {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) : diskToothHerglotz n p s=0 := by
  let M := circleMinimum n p
  have hM : M≠0 := (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).ne'
  let u (t : CirclePoint) := (extremalDensity n p t:ℂ)*toothKernel s (AddCircle.toCircle t:ℂ)
  let v (t : CirclePoint) := ((AddCircle.toCircle t:ℂ).im*extremalDensity n p t:ℝ)
  have hvcont : Continuous v := by
    have he : Continuous (extremalDensity n p) :=
      (coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm.rpow_const
        (fun _ => Or.inr (by linarith [p.2]))
    exact (Complex.continuous_im.comp (continuous_induced_dom.comp AddCircle.continuous_toCircle)).mul he
  have hv : Integrable v circleProbability := hvcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsin : (∫ t,v t ∂circleProbability)=0 := actual_extremal_sine_moment p
  have he (t : CirclePoint) :
      toothKernel s (AddCircle.toCircle t:ℂ)*(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)=
      (((1-(s.re:ℂ))*u t)-Complex.I*((v t:ℂ)+(s.im:ℂ)*(extremalDensity n p t:ℂ)))/(M:ℂ) := by
    let z : ℂ := AddCircle.toCircle t
    have hz : ‖z‖=1 := Circle.norm_coe _
    have hs' : ‖s‖=1 := (actual_extremal_root_property p hs).1
    unfold toothWeight
    rw [normalizedExtremalWeight_boundary]
    push_cast
    change toothKernel s z*((1-(z.re:ℂ))*((extremalDensity n p t:ℂ)/(M:ℂ)))=_
    by_cases ht : z=s
    · simp [u,v,actual_root_density_zero p hs ht]
    · rw [show toothKernel s z*((1-(z.re:ℂ))*((extremalDensity n p t:ℂ)/(M:ℂ)))=
        ((1-(z.re:ℂ))*toothKernel s z)*(extremalDensity n p t:ℂ)/(M:ℂ) by ring,
        toothKernel_weight_identity hs' hz ht]
      unfold u v
      push_cast
      ring
  rw [toothWeight_haar_eq]
  simp_rw [he]
  have hu : Integrable u circleProbability := actual_rootHerglotz_weighted_integrable p hs
  have hvC : Integrable (fun t => (v t:ℂ)) circleProbability := hv.ofReal
  have hD : Integrable (fun t => (s.im:ℂ)*(extremalDensity n p t:ℂ)) circleProbability := (actual_extremalDensity_integrable n p).ofReal.const_mul _
  have h₁ : Integrable (fun t => (1-(s.re:ℂ))*u t) circleProbability := hu.const_mul _
  have h₂ : Integrable (fun t => Complex.I*((v t:ℂ)+(s.im:ℂ)*(extremalDensity n p t:ℂ))) circleProbability := (hvC.add hD).const_mul _
  rw [integral_div,integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,integral_add hvC hD,
    integral_complex_ofReal,hsin,Complex.ofReal_zero,zero_add,integral_const_mul,
    integral_complex_ofReal,actual_extremalDensity_integral,actual_rootHerglotz_weighted_integral p hs]
  rw [show (1-(s.re:ℂ))*((M:ℂ)*toothKernel s 1)=
    (M:ℂ)*((1-(s.re:ℂ))*toothKernel s 1) by ring,
    toothKernel_at_evaluation (actual_extremal_root_property p hs).1 (actual_extremal_root_property p hs).2]
  ring

theorem actual_tooth_seam_zero (n : ℕ) (p : StrictExponent) : diskToothHerglotz n p 1=0 := by
  let M := circleMinimum n p
  have hM : M≠0 := (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).ne'
  have he (t : CirclePoint) : toothKernel 1 (AddCircle.toCircle t:ℂ)*
      (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)=
      -Complex.I*((((AddCircle.toCircle t:ℂ).im*extremalDensity n p t):ℝ):ℂ)/(M:ℂ) := by
    let z : ℂ := AddCircle.toCircle t
    have hz : ‖z‖=1 := Circle.norm_coe _
    unfold toothWeight
    rw [normalizedExtremalWeight_boundary]
    push_cast
    change toothKernel 1 z*((1-(z.re:ℂ))*((extremalDensity n p t:ℂ)/(M:ℂ)))=_
    by_cases ht : z=1
    · simp [ht,z] 
    · rw [show toothKernel 1 z*((1-(z.re:ℂ))*((extremalDensity n p t:ℂ)/(M:ℂ)))=
        ((1-(z.re:ℂ))*toothKernel 1 z)*(extremalDensity n p t:ℂ)/(M:ℂ) by ring,
        toothKernel_weight_identity norm_one hz ht]
      simp
      ring
  rw [toothWeight_haar_eq]
  simp_rw [he]
  rw [integral_div,integral_const_mul,integral_complex_ofReal,actual_extremal_sine_moment p,
    Complex.ofReal_zero,mul_zero,zero_div]

end R552
