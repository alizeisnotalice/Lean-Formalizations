module
public import R552.ActualCircleRootFactors
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

theorem unit_pair_factor {z b : ℂ} (hz : ‖z‖=1) (hb : b≠0) :
    (z-b)*(z-(conj b)⁻¹)=(-z*(conj b)⁻¹)*((‖z-b‖^2:ℝ):ℂ) := by
  have hz1 : z*conj z=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have he : z-(conj b)⁻¹=(-z*(conj b)⁻¹)*conj (z-b) := by
    rw [map_sub]
    have hs : conj b≠0 := fun h => hb (by simpa using congrArg conj h)
    field_simp
    calc
      _ = z*conj b-1 := by first | ring | linear_combination 2*hz1 | linear_combination -2*hz1 | linear_combination hz1 | linear_combination -hz1
      _ = _ := by linear_combination hz1
  rw [he,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

theorem unit_one_square {z : ℂ} (hz : ‖z‖=1) :
    (z-1)^2=(-z)*((‖z-1‖^2:ℝ):ℂ) := by
  simpa [pow_two] using unit_pair_factor (b:=1) hz one_ne_zero

theorem real_inner_common_factor (w : ℂ) (s t : ℝ) :
    inner ℝ (w*(s:ℂ)) (w*(t:ℂ))=s*t*‖w‖^2 := by
  rw [show w*(s:ℂ)=s • w by simp [Complex.real_smul,mul_comm],
    show w*(t:ℂ)=t • w by simp [Complex.real_smul,mul_comm]]
  rw [inner_smul_left,inner_smul_right,real_inner_self_eq_norm_sq]
  simp
  ring

theorem actual_reciprocal_pair_impossible {n : ℕ} (p : StrictExponent)
    (b : ℂ) (hb : b≠0) (Q : Polynomial ℂ)
    (hfac : coeffPolynomial (normalizedExtremizer n p)=
      (X-C b)*(X-C ((conj b)⁻¹))*Q) : False := by
  let a := normalizedExtremizer n p
  let P := coeffPolynomial a
  let B : Polynomial ℂ := C ((conj b)⁻¹)*(X-1)^2*Q
  obtain ⟨ha,hm,hmin⟩ := normalizedExtremizer_spec n p
  have hP : P≠0 := by
    intro h
    have h1 := ha
    rw [←coeffPolynomial_eval] at h1
    change P.eval 1=1 at h1
    simp [h] at h1
  have hQ : Q≠0 := fun h => hP (by change coeffPolynomial (normalizedExtremizer n p)=0; rw [hfac,h,mul_zero])
  have hdeg : B.natDegree≤n := by
    have hPdeg := coeffPolynomial_degree a
    change P.natDegree≤n at hPdeg
    rw [show P=(X-C b)*(X-C ((conj b)⁻¹))*Q from hfac,
      natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hQ,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C] at hPdeg
    have h1 : B.natDegree≤2+Q.natDegree := by
      unfold B
      apply natDegree_mul_le_of_le _ le_rfl
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_pow,show (1:Polynomial ℂ)=C 1 by simp,natDegree_X_sub_C]
    omega
  have hB1 : B.eval 1=0 := by simp [B]
  have hform (z : ℂ) (hz : ‖z‖=1) :
      inner ℝ (P.eval z) (B.eval z)=‖z-b‖^2*‖z-1‖^2*‖(-z*(conj b)⁻¹)*Q.eval z‖^2 := by
    have he : P=(X-C b)*(X-C ((conj b)⁻¹))*Q := hfac
    rw [he,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
      unit_pair_factor hz hb]
    unfold B
    simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_one]
    rw [unit_one_square hz]
    rw [show (-z*(conj b)⁻¹)*(↑(‖z-b‖^2):ℂ)*Q.eval z=
      ((-z*(conj b)⁻¹)*Q.eval z)*(↑(‖z-b‖^2):ℂ) by ring,
      show (conj b)⁻¹*((-z)*(↑(‖z-1‖^2):ℂ))*Q.eval z=
      ((-z*(conj b)⁻¹)*Q.eval z)*(↑(‖z-1‖^2):ℂ) by ring,
      real_inner_common_factor]
  apply actual_polynomial_stationarity_sign p.2 a B hdeg ha hB1 hm
  · intro z hz
    rw [hform z hz]
    positivity
  · obtain ⟨t,hqt,h1,hb'⟩ := actual_circle_polynomial_avoid hQ b
    refine ⟨t,?_⟩
    let z : ℂ := AddCircle.toCircle t
    have hz : ‖z‖=1 := Circle.norm_coe _
    change 0< inner ℝ (P.eval z) (B.eval z)
    rw [hform z hz]
    have hzn : z≠0 := fun h => by simp [h] at hz
    have hbn : conj b≠0 := fun h => hb (by simpa using congrArg conj h)
    have hq : (-z*(conj b)⁻¹)*Q.eval z≠0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hzn) (inv_ne_zero hbn)) hqt
    exact mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hb')) _)
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) _))
      (pow_pos (norm_pos_iff.mpr hq) _)

theorem actual_nonunit_root_impossible {n : ℕ} (p : StrictExponent) {b : ℂ} (hb : b≠0)
    (hroot : (coeffPolynomial (normalizedExtremizer n p)).IsRoot b) : ‖b‖=1 := by
  by_contra hh
  obtain ⟨Q,hQ⟩ := two_distinct_root_factor (reciprocal_distinct_of_nonunit hb hh)
    hroot (actual_extremizer_reciprocal_root p hb hroot)
  exact actual_reciprocal_pair_impossible p b hb Q hQ

theorem actual_unit_double_root_impossible {n : ℕ} (p : StrictExponent) {b : ℂ} (hb : ‖b‖=1) :
    ¬(X-C b)^2 ∣ coeffPolynomial (normalizedExtremizer n p) := by
  rintro ⟨Q,hQ⟩
  have hbn : b≠0 := fun h => by simp [h] at hb
  have h1 : b*conj b=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]; norm_num
  have hconj : conj b≠0 := fun h => hbn (by simpa using congrArg conj h)
  have he : b=(conj b)⁻¹ := by
    rw [←one_div]
    apply (eq_div_iff hconj).2
    simpa using h1
  apply actual_reciprocal_pair_impossible p b hbn Q
  rw [←he,←pow_two]
  exact hQ

end R552
