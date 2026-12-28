module
public import R552.ActualDegreeTwoEntropy
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Interval


theorem degreeTwo_total_entropy {p : StrictExponent} (hp : 2<(p:ℝ)) {l : ℝ}
    (hform : normalizedExtremizer 2 p=degreeTwoCoeff l) :
    (∫ x in 1-2*l..1,degreeTwoEnt p x*degreeTwoWeight l x) <
      (∫ x in 1-2*l..1, |x|^(p:ℝ)*degreeTwoWeight l x)/((p:ℝ)+1) := by
  have hl := degreeTwo_parameter_ge hp hform
  have hl' : 1/2<l := lt_of_lt_of_le (by norm_num) hl
  have ha : 1-2*l≤0 := by linarith
  have hsub {u v:ℝ} (hu:1-2*l≤u) (hv:v≤1) (huv:u≤v) : [[u,v]]⊆[[1-2*l,1]] := by
    rw [uIcc_of_le huv,uIcc_of_le (by linarith)]
    intro x hx; exact ⟨hu.trans hx.1,hx.2.trans hv⟩
  have split {f : ℝ→ℝ} (hf:IntervalIntegrable f volume (1-2*l) 1) :
      (∫ x in 1-2*l..1,f x)=(∫ x in 1-2*l..0,f x)+(∫ x in (0:ℝ)..1,f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (hsub le_rfl zero_le_one ha))
      (hf.mono_set (hsub ha le_rfl zero_le_one))).symm
  have hJ := degreeTwo_integrable l (by linarith) (degreeTwoJ_continuous hp.le)
  have hJpos : (∫ x in (0:ℝ)..1,degreeTwoJ p x*degreeTwoWeight l x) = degreeTwoHInt p l := by
    unfold degreeTwoHInt
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change degreeTwoJ p x*degreeTwoWeight l x=degreeTwoH p x*degreeTwoWeight l x
    rcases eq_or_lt_of_le hx.1 with h|h
    · rw [←h]
      simp [degreeTwoJ,degreeTwoSigned,degreeTwoH,Real.zero_rpow (by linarith : (p:ℝ)-1≠0)]
    · rw [degreeTwoJ_pos_eq_H hp.le h]
  have hJs := degreeTwo_stationarity p hp.le hform
  rw [split hJ,hJpos] at hJs
  have hJn : (∫ x in 1-2*l..0,degreeTwoJ p x*degreeTwoWeight l x) = -degreeTwoHInt p l := by linarith
  have hE := degreeTwo_integrable l (by linarith) (degreeTwoEnt_cont (by linarith : 0<(p:ℝ)))
  have hEpos := degreeTwo_pos_entropy hp.le hl'
  have hEneg := degreeTwo_neg_entropy hp.le hl'
  rw [hJn] at hEneg
  have hB := degreeTwo_B_bound hp.le hl'
  have hEnt : (∫ x in 1-2*l..1,degreeTwoEnt p x*degreeTwoWeight l x) ≤
      ((32/25:ℝ)-3/(4*(p:ℝ)+6))*degreeTwoHInt p l := by
    rw [split hE]
    have hB' : 3/(4*(p:ℝ)+6)*degreeTwoHInt p l ≤ degreeTwoBInt p l/2 := by
      have he : (3:ℝ)/(4*(p:ℝ)+6)= (3/(2*(p:ℝ)+3))/2 := by field_simp; ring
      rw [he,div_mul_eq_mul_div]
      linarith
    linarith
  have hHpos := degreeTwoHInt_pos hp.le hl'
  have hnum := mul_lt_mul_of_pos_right (actual_degree_two_scalar_entropy hp.le) hHpos
  have hM := degreeTwo_M_bound hp.le hl
  have hMtot : degreeTwoMInt p l ≤ (∫ x in 1-2*l..1,|x|^(p:ℝ)*degreeTwoWeight l x) := by
    have hint := degreeTwo_integrable l (by linarith) (continuous_abs.rpow_const (fun _=>Or.inr (by linarith : 0≤(p:ℝ))))
    rw [split hint]
    have hzero : 0≤∫ x in 1-2*l..0, |x|^(p:ℝ)*degreeTwoWeight l x :=
      intervalIntegral.integral_nonneg_of_forall ha (fun x=>mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (degreeTwo_weight_nonneg l x))
    have he : (∫ x in (0:ℝ)..1, |x|^(p:ℝ)*degreeTwoWeight l x)=degreeTwoMInt p l := by
      unfold degreeTwoMInt
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      change |x|^(p:ℝ)*degreeTwoWeight l x=degreeTwoM p x*degreeTwoWeight l x
      rw [abs_of_nonneg hx.1]
      rfl
    rw [he]
    linarith
  refine hEnt.trans_lt (hnum.trans_le ?_)
  have hden : 0<(p:ℝ)+1 := by linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hM.trans hMtot) hden.le

theorem actual_degree_two_log_derivative_pos (p:StrictExponent) (hp:2<(p:ℝ)) :
    0<deriv (fun q=>Real.log (denominator (2:ℝ) (circleMinimum 2) q)) p := by
  obtain ⟨l,hform⟩ := degreeTwo_extremizer_form p
  have hl : 0<l := lt_trans (by norm_num) (degreeTwo_extremizer_parameter_pos p hform)
  have hM : 0<circleMinimum 2 p := inv_pos.mpr (circleEvaluation_positive (by linarith))
  have hmc : circleMinimum 2 p =
     Real.pi⁻¹*(∫ x in 1-2*l..1,|x|^(p:ℝ)*degreeTwoWeight l x) := by
    rw [←normalizedExtremizer_minimum p,hform,coeffMoment]
    simp_rw [degreeTwoCoeff_boundary_norm]
    exact degreeTwo_circle_arcsine l hl _ (continuous_abs.rpow_const fun _ => Or.inr (by linarith : 0≤(p:ℝ)))
  have hec : -coeffEntropy p (normalizedExtremizer 2 p) =
      Real.pi⁻¹*(∫ x in 1-2*l..1,degreeTwoEnt p x*degreeTwoWeight l x) := by
    rw [hform,coeffEntropy,←integral_neg]
    simp_rw [degreeTwoCoeff_boundary_norm,degreeTwoEnt]
    exact degreeTwo_circle_arcsine l hl _ (degreeTwoEnt_cont (by linarith : 0<(p:ℝ)))
  have hE := degreeTwo_total_entropy hp hform
  have h := mul_lt_mul_of_pos_left hE (inv_pos.mpr Real.pi_pos)
  rw [←hec,←mul_div_assoc,←hmc] at h
  have hden : 0<(p:ℝ)+1 := by linarith
  have hN : 0<circleMinimum 2 p+((p:ℝ)+1)*coeffEntropy p (normalizedExtremizer 2 p) := by
    rw [lt_div_iff₀ hden] at h
    nlinarith
  have hd := hasDerivAt_denominator (n:=(2:ℝ)) (actual_circle_minimum_derivative (n:=2) p.2)
  have hdenom : 0<denominator (2:ℝ) (circleMinimum 2) p := by
    unfold denominator
    exact mul_pos (by linarith) hM
  rw [(hd.log hdenom.ne').deriv]
  apply div_pos _ hdenom
  convert hN using 1
  ring

end R552
