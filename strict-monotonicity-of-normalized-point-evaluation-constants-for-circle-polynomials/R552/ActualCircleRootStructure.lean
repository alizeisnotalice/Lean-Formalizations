module
public import R552.ActualCircleRootVariations
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

theorem actual_extremizer_full_degree {n : ℕ} (p : StrictExponent) :
    (coeffPolynomial (normalizedExtremizer n p)).natDegree=n := by
  let a := normalizedExtremizer n p
  let P := coeffPolynomial a
  obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
  have hP : P≠0 := by
    intro h
    rw [←coeffPolynomial_eval] at ha
    change P.eval 1=1 at ha
    simp [h] at ha
  apply le_antisymm (coeffPolynomial_degree a)
  by_contra! hl
  have hzero := actual_extremizer_zero_eval_of_degree_lt p hl
  change P.eval 0=0 at hzero
  have hdvd : (X:Polynomial ℂ) ∣ P := Polynomial.X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact hzero)
  obtain ⟨Q,hQ⟩ := hdvd
  have hQn : Q≠0 := fun h => hP (by simp [hQ,h])
  let B : Polynomial ℂ := -(X-1)^2*Q
  have hB : B.natDegree≤n := by
    change P.natDegree<n at hl
    rw [hQ,natDegree_mul X_ne_zero hQn,natDegree_X] at hl
    have h' : B.natDegree≤2+Q.natDegree := by
      unfold B
      apply natDegree_mul_le_of_le _ le_rfl
      rw [natDegree_neg,natDegree_pow]
      rw [show (1:Polynomial ℂ)=C 1 by simp,natDegree_X_sub_C]
    omega
  have hB1 : B.eval 1=0 := by simp [B]
  have hform (z : ℂ) (hz : ‖z‖=1) : inner ℝ (P.eval z) (B.eval z)=
      ‖z-1‖^2*‖z*Q.eval z‖^2 := by
    rw [hQ,eval_mul,eval_X]
    unfold B
    simp only [eval_mul,eval_neg,eval_pow,eval_sub,eval_X,eval_one]
    rw [unit_one_square hz]
    rw [show -((-z)*(↑(‖z-1‖^2):ℂ))*Q.eval z=
      (z*Q.eval z)*(↑(‖z-1‖^2):ℂ) by ring]
    have H := real_inner_common_factor (z*Q.eval z) 1 (‖z-1‖^2)
    simp only [Complex.ofReal_one,mul_one,one_mul] at H
    exact H
  apply actual_polynomial_stationarity_sign p.2 a B hB ha hB1 hm
  · intro z hz; rw [hform z hz]; positivity
  · obtain ⟨t,hqt,h1,_⟩ := actual_circle_polynomial_avoid hQn 1
    refine ⟨t,?_⟩
    let z : ℂ := AddCircle.toCircle t
    have hz : ‖z‖=1 := Circle.norm_coe _
    change 0< inner ℝ (P.eval z) (B.eval z)
    rw [hform z hz]
    exact mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) _)
      (pow_pos (norm_pos_iff.mpr (mul_ne_zero (fun h => by simp [h] at hz) hqt)) _)

theorem actual_extremizer_constant_ne_zero {n : ℕ} (p : StrictExponent) :
    (coeffPolynomial (normalizedExtremizer n p)).eval 0≠0 := by
  let a := normalizedExtremizer n p
  have hP : (coeffPolynomial a).coeff n≠0 := by
    have he := actual_extremizer_full_degree (n:=n) p
    obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
    have hn : coeffPolynomial a≠0 := by
      intro h; rw [←coeffPolynomial_eval,show coeffPolynomial a=0 from h] at ha; simp at ha
    have H := Polynomial.leadingCoeff_ne_zero.mpr hn
    change (coeffPolynomial a).coeff (coeffPolynomial a).natDegree≠0 at H
    change (coeffPolynomial a).natDegree=n at he
    simpa only [he] using H
  have hpal := (actual_extremizer_real_palindromic n p).2 (0:Fin (n+1))
  have hv : (0:Fin (n+1)).rev=Fin.last n := by ext; simp [Fin.val_rev]
  change a (0:Fin (n+1)).rev=a 0 at hpal
  rw [hv,←coeffPolynomial_coeff a (Fin.last n),←coeffPolynomial_coeff a 0] at hpal
  change (coeffPolynomial a).eval 0≠0
  rw [←Polynomial.coeff_zero_eq_eval_zero]
  change (coeffPolynomial a).coeff ((0:Fin (n+1)):ℕ)≠0
  rw [←hpal]
  exact hP

theorem actual_extremizer_unit_roots {n : ℕ} (p : StrictExponent) :
    ∀ z : ℂ,(coeffPolynomial (normalizedExtremizer n p)).IsRoot z→‖z‖=1 := by
  intro z hz
  have hzn : z≠0 := fun h => actual_extremizer_constant_ne_zero p (h ▸ hz)
  exact actual_nonunit_root_impossible p hzn hz

theorem actual_extremizer_unit_simple_roots {n : ℕ} (p : StrictExponent) :
    ∀ z : ℂ,(coeffPolynomial (normalizedExtremizer n p)).IsRoot z→
      ¬(X-C z)^2 ∣ coeffPolynomial (normalizedExtremizer n p) := by
  intro z hz
  exact actual_unit_double_root_impossible p (actual_extremizer_unit_roots p z hz)

end R552
