module
public import R552.ActualComplexStationarity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

def rootCauchyDensity (n : ℕ) (p : StrictExponent) (w : ℂ) (t : CirclePoint) : ℂ :=
    (extremalDensity n p t:ℂ)/((AddCircle.toCircle t:ℂ)-w)

theorem actual_rootCauchy_integrable {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈(extremalPolynomial n p).roots) :
    Integrable (rootCauchyDensity n p w) circleProbability := by
  let P := extremalPolynomial n p
  let a := normalizedExtremizer n p
  have hroot := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hw
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have ha : Continuous (coeffBoundary a) :=
    coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)
  have hQc : Continuous (fun t : CirclePoint => Q.eval (AddCircle.toCircle t:ℂ)) :=
    Q.continuous.comp (continuous_induced_dom.comp AddCircle.continuous_toCircle)
  have hc : Continuous (fun t : CirclePoint => complexVariation p (coeffBoundary a t)
    (Q.eval (AddCircle.toCircle t:ℂ))) := (complexVariation_continuous p.2).comp (ha.prodMk hQc)
  apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
  filter_upwards with t
  rw [complexVariation_eq_ratio (show 0<(p:ℝ) by linarith [p.2])]
  let z : ℂ := AddCircle.toCircle t
  have he : coeffBoundary a t=(z-w)*Q.eval z := by
    rw [coeffBoundary,←coeffPolynomial_eval,show coeffPolynomial a=P from rfl]
    simp [P,hQ,z]
  unfold rootCauchyDensity extremalDensity
  change ((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)*(Q.eval z/coeffBoundary a t)=
    ((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)/(z-w)
  by_cases h : Q.eval z=0
  · simp [he,h,Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
  · by_cases hzw : z=w
    · simp [he,hzw,Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
    · rw [he]
      field_simp [sub_ne_zero.mpr hzw,h]

theorem actual_rootCauchy_identity {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈(extremalPolynomial n p).roots) :
    (∫ t,rootCauchyDensity n p w t ∂circleProbability)=
      (circleMinimum n p:ℂ)/(1-w) := by
  let P := extremalPolynomial n p
  let a := normalizedExtremizer n p
  have hroot := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hw
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hQn : Q≠0 := fun h => extremalPolynomial_ne_zero n p (by simp [hQ,h])
  have hdeg : 1+Q.natDegree≤n := by
    have h := coeffPolynomial_degree a
    change P.natDegree≤n at h
    rwa [show P=(X-C w)*Q from hQ,natDegree_mul (X_sub_C_ne_zero _) hQn,natDegree_X_sub_C] at h
  let B : Polynomial ℂ := (X-1)*Q
  have hsub : (X-1 : Polynomial ℂ).natDegree≤1 := by simpa only [Polynomial.C_1] using (natDegree_X_sub_C_le (1:ℂ))
  have hB : B.natDegree≤n := (natDegree_mul_le_of_le hsub (le_refl Q.natDegree)).trans hdeg
  have hB1 : B.eval 1=0 := by simp [B]
  obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
  have hs := actual_polynomial_ratio_stationarity p.2 a B hB ha hB1 hm
  have he (t : CirclePoint) :
      ((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)*(B.eval (AddCircle.toCircle t:ℂ)/coeffBoundary a t)=
      (extremalDensity n p t:ℂ)+(w-1)*rootCauchyDensity n p w t := by
    let z : ℂ := AddCircle.toCircle t
    have hPval : coeffBoundary a t=(z-w)*Q.eval z := by
      rw [coeffBoundary,←coeffPolynomial_eval,show coeffPolynomial a=P from rfl]
      simp [P,hQ,z]
    have hBval : B.eval z=(z-1)*Q.eval z := by simp [B]
    unfold extremalDensity rootCauchyDensity
    change ((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)*(B.eval z/coeffBoundary a t)=
      ((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)+(w-1)*(((‖coeffBoundary a t‖^(p:ℝ):ℝ):ℂ)/(z-w))
    rw [hPval,hBval]
    by_cases hz : z=w
    · simp [hz,Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
    by_cases hq : Q.eval z=0
    · simp [hq,Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
    · field_simp [sub_ne_zero.mpr hz,hq]
      ring
  simp_rw [he] at hs
  have hi₁ : Integrable (fun t => (extremalDensity n p t:ℂ)) circleProbability :=
    (actual_extremalDensity_integrable n p).ofReal
  have hi₂ : Integrable (fun t => (w-1)*rootCauchyDensity n p w t) circleProbability :=
    (actual_rootCauchy_integrable p hw).const_mul _
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_complex_ofReal,
    actual_extremalDensity_integral] at hs
  have hne : 1-w≠0 := sub_ne_zero.mpr (actual_extremal_root_property p hw).2.symm
  apply (eq_div_iff hne).mpr
  linear_combination -hs

end R552
