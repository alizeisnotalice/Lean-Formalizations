module
public import R552.ActualDegreeTwoMoments
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Interval

theorem degreeTwo_log_half_bound {x:ℝ} (hx:0<x) (hx1:x≤1) :
    -Real.log x≤(x⁻¹-x)/2 := by
  let f := fun x:ℝ=>Real.log x+(x⁻¹-x)/2
  let g := fun x:ℝ=>x⁻¹+(-(x^2)⁻¹-1)/2
  have hd (y:ℝ) (hy:0<y) : HasDerivAt f (g y) y := by
    have h := (Real.hasDerivAt_log hy.ne').add
      (((hasDerivAt_inv hy.ne').sub (hasDerivAt_id y)).div_const 2)
    convert h using 1
    rfl
  have hanti : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro y hy; exact (hd y hy).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro y hy; exact (hd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro y hy
      rw [(hd y hy).deriv]
      unfold g
      have he : y⁻¹+(-(y^2)⁻¹-1)/2 = -(y-1)^2/(2*y^2) := by field_simp [show y≠0 from ne_of_gt hy]; ring
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have h := hanti hx zero_lt_one hx1
  unfold f at h
  norm_num at h
  linarith

def degreeTwoEnt (p x:ℝ) : ℝ := -powerEntropy |x| p

theorem degreeTwoEnt_cont {p:ℝ} (hp:0<p) : Continuous (degreeTwoEnt p) := by
  have h : Continuous (fun x : ℝ => powerEntropy (‖x‖₊:ℝ) (⟨p,hp⟩:PositiveExponent)) :=
    powerEntropy_joint_continuous.comp (continuous_nnnorm.prodMk continuous_const)
  convert h.neg using 1
  funext x
  simp [degreeTwoEnt,Real.norm_eq_abs]

theorem degreeTwo_pos_entropy {p l:ℝ} (hp:2≤p) (hl:1/2<l) :
    (∫ x in (0:ℝ)..1,degreeTwoEnt p x*degreeTwoWeight l x)≤
        degreeTwoHInt p l-degreeTwoBInt p l/2 := by
  have hH := degreeTwo_positive_integrable hl (degreeTwoH_cont hp).continuousOn
  have hB := degreeTwo_positive_integrable hl (degreeTwoB_cont hp).continuousOn
  have hE := degreeTwo_positive_integrable hl (degreeTwoEnt_cont (by linarith : 0<p)).continuousOn
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hE (hH.sub (hB.div_const 2))
    (fun x hx=>by
      have hlog := degreeTwo_log_half_bound hx.1 hx.2.le
      have hpw := Real.rpow_nonneg hx.1.le p
      have hm := mul_le_mul_of_nonneg_right hlog hpw
      have he : (x⁻¹-x)/2*x^p = degreeTwoH p x-((1-x)*degreeTwoH p x)/2 := by
        unfold degreeTwoH
        rw [show x^p=x^(p-1)*x by rw [←Real.rpow_add_one hx.1.ne']; congr 1; ring]
        field_simp [hx.1.ne']
        ring
      rw [he] at hm
      have hneg : degreeTwoEnt p x≤degreeTwoH p x-((1-x)*degreeTwoH p x)/2 := by
        unfold degreeTwoEnt powerEntropy
        rw [abs_of_pos hx.1]
        nlinarith
      calc
        _≤(degreeTwoH p x-((1-x)*degreeTwoH p x)/2)*degreeTwoWeight l x :=
          mul_le_mul_of_nonneg_right hneg (degreeTwo_weight_nonneg l x)
        _ = _ := by ring)
  rw [intervalIntegral.integral_sub hH (hB.div_const 2),intervalIntegral.integral_div] at h
  exact h

theorem degreeTwo_neg_entropy {p l:ℝ} (hp:2≤p) (hl:1/2<l) :
    (∫ x in 1-2*l..0,degreeTwoEnt p x*degreeTwoWeight l x) ≤
      -(7/25:ℝ)*(∫ x in 1-2*l..0,degreeTwoJ p x*degreeTwoWeight l x) := by
  have hI : 1-2*l≤0 := by linarith
  have hsub : [[1-2*l,(0:ℝ)]]⊆[[1-2*l,1]] := by
    rw [uIcc_of_le hI,uIcc_of_le (by linarith)]
    intro x hx; exact ⟨hx.1,hx.2.trans zero_le_one⟩
  have hE := (degreeTwo_integrable l (by linarith) (degreeTwoEnt_cont (by linarith : 0<p))).mono_set hsub
  have hJ := (degreeTwo_integrable l (by linarith) (degreeTwoJ_continuous hp)).mono_set hsub
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hI hE (hJ.const_mul (-(7/25:ℝ))) (fun x hx=>by
    have hs : 0< -x := neg_pos.mpr hx.2
    have h := mul_le_mul_of_nonneg_right (actual_negative_entropy_point hs).le (Real.rpow_nonneg hs.le (p-1))
    have hpow : (-x)^(p-1)*(-x)=(-x)^p := by rw [←Real.rpow_add_one hs.ne']; congr 1; ring
    have hpow' : (-x)^(p-2)*(-x)=(-x)^(p-1) := by rw [←Real.rpow_add_one hs.ne']; congr 1; ring
    have hneg : degreeTwoEnt p x≤-(7/25:ℝ)*degreeTwoJ p x := by
      unfold degreeTwoEnt powerEntropy degreeTwoJ degreeTwoSigned
      rw [abs_of_neg hx.2]
      rw [←hpow,←hpow']
      calc
        _ = - -x * Real.log (-x) * ((-x)^(p-2)*(-x)) := by ring
        _ ≤ (7/25:ℝ)*(1+ -x)*((-x)^(p-2)*(-x)) := by rw [hpow']; exact h
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right hneg (degreeTwo_weight_nonneg l x)).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul] at h
  exact h

end R552
