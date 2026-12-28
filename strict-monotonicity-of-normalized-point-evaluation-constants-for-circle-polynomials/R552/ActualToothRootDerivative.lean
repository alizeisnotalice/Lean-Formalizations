module
public import R552.ActualToothRootZeros
public import R552.ActualCircleChordIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothBoundaryDerivative (n : ℕ) (p : StrictExponent) (s : ℂ) : ℝ :=
    ∫ t : CirclePoint, 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2
      ∂circleProbability

theorem actual_boundaryDerivative_seam_integrand {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : ‖z‖=1) (h1 : z≠1) :
    2*toothWeight n p z/‖z-1‖^2=normalizedExtremalWeight n p z := by
  have he : ‖z-1‖^2=2*(1-z.re) := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have h0 : z.re^2+z.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using (show Complex.normSq z=1 from by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
    simp [Complex.sub_re,Complex.sub_im]
    nlinarith
  have hn : ‖z-1‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h1)
  have hpos : 1-z.re≠0 := by intro h; rw [h,mul_zero] at he; exact hn (sq_eq_zero_iff.mp he)
  rw [he,toothWeight]
  field_simp

theorem actual_boundaryDerivative_root_integrable {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) :
    Integrable (fun t : CirclePoint => 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2)
      circleProbability := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hs)
  let f (t : CirclePoint) := 2*(1-(z t).re)*‖Q.eval (z t)‖^(p:ℝ)/circleMinimum n p
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hz))).mul
      ((Q.continuous.comp hz).norm.rpow_const (fun _ => Or.inr (by linarith [p.2])))).div_const _
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  have hsu := (actual_extremal_root_property p hs).1
  have hmul : s*conj s=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hsu]; norm_num
  have heq (t : CirclePoint) : ‖z t-s‖=‖1-conj s*z t‖ := by
    rw [show 1-conj s*z t=conj s*(s-z t) by linear_combination -hmul, norm_mul,Complex.norm_conj,hsu,one_mul,norm_sub_rev]
  have hg : Integrable (fun t => ‖z t-s‖^((p:ℝ)-2)) circleProbability := by
    simp_rw [heq]
    exact rotated_chord_integrable (by linarith [p.2]) hsu
  have hi : Integrable (fun t => f t*‖z t-s‖^((p:ℝ)-2)) circleProbability :=
    hg.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hC ⟨t,mem_univ _,rfl⟩)
  have he : ∀ᵐ t ∂circleProbability,
      f t*‖z t-s‖^((p:ℝ)-2)=2*toothWeight n p (z t)/‖z t-s‖^2 := by
    have hneq := actual_circle_ae_ne (s:=s) (actual_extremal_root_property p hs).1
    filter_upwards [hneq] with t ht
    have hp0 : 0<‖z t-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    unfold toothWeight normalizedExtremalWeight f
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [Real.rpow_sub hp0,show (‖z t-s‖:ℝ)^(2:ℝ)=‖z t-s‖^2 by norm_num]
    ring
  exact hi.congr he

theorem actual_boundaryDerivative_positive {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) : 0<toothBoundaryDerivative n p s := by
  let f (t : CirclePoint) := 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2
  have hnn (t : CirclePoint) : 0≤f t :=
    div_nonneg (mul_nonneg (by norm_num) (toothWeight_nonnegative p (Circle.norm_coe _))) (sq_nonneg _)
  have hn : ∀ᵐ t ∂circleProbability,f t>0 := by
    have hS := actual_extremal_root_property p hs
    have h0 := actual_circle_ae_ne (s:=1) norm_one
    have h1 := actual_circle_ae_ne (s:=s) hS.1
    have hP := actual_circle_polynomial_ae_ne_zero (extremalPolynomial_ne_zero n p)
    filter_upwards [h0,h1,hP] with t ht0 ht1 htP
    exact div_pos (mul_pos (by norm_num) (toothWeight_positive p (Circle.norm_coe _) ht0 htP))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht1)))
  unfold toothBoundaryDerivative
  apply lt_of_le_of_ne (integral_nonneg hnn)
  intro h
  have hzero := (integral_eq_zero_iff_of_nonneg hnn (actual_boundaryDerivative_root_integrable p hs)).mp h.symm
  have H : ∀ᵐ t ∂circleProbability,False := by filter_upwards [hn,hzero] with t hpos hz; exact hpos.ne' hz
  haveI : NeBot (ae circleProbability) := (MeasureTheory.ae_neBot).mpr (by infer_instance : NeZero circleProbability).ne
  exact (H.exists).choose_spec

/-- The genuine integrand of the angular derivative is a positive squared
chord inverse, not an independently posited sign. -/
theorem toothBoundaryDerivative_kernel {s z : ℂ} (hs : ‖s‖=1) (hz : ‖z‖=1)
    (h : z≠s) : -s*(2*z/(z-s)^2)=(2/‖z-s‖^2:ℝ) := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hz0 : z≠0 := by intro h; simp [h] at hz
  have hns : ‖z-s‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have H : ((‖z-s‖^2:ℝ):ℂ)=(z-s)*(z⁻¹-s⁻¹) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj, map_sub,unit_conj_inv hs,unit_conj_inv hz]
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,H]
  field_simp [hs0,hz0,sub_ne_zero.mpr h]
  ring
end R552
