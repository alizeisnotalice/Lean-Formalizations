module
public import R552.ActualDegreeTwoBase
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Interval

theorem degreeTwo_J_base_pos {p:ℝ} (hp:2<p) :
    0<∫ x in -(1/3:ℝ)..1,degreeTwoJ p x*degreeTwoWeight (2/3) x := by
  let a : ℝ := 1/3
  let c := a^(p-2)
  let D := fun x=> (degreeTwoJ p x-c*degreeTwoJ 2 x)*degreeTwoWeight (2/3) x
  have hi (q:ℝ) (hq:2≤q) : IntervalIntegrable (fun x=>degreeTwoJ q x*degreeTwoWeight (2/3) x) volume (-a) 1 := by
    simpa [a,show (1:ℝ)-2*(2/3)= -(1/3:ℝ) by norm_num] using
      degreeTwo_integrable (2/3) (by norm_num) (degreeTwoJ_continuous hq)
  have hD : IntervalIntegrable D volume (-a) 1 := by
    have h := degreeTwo_integrable (2/3) (by norm_num) ((degreeTwoJ_continuous hp.le).sub ((continuous_const : Continuous (fun _ : ℝ => c)).mul (degreeTwoJ_continuous le_rfl)))
    simpa [D,a,show (1:ℝ)-2*(2/3)= -(1/3:ℝ) by norm_num] using h
  have ha : 0<a := by norm_num [a]
  have ha1 : a<1 := by norm_num [a]
  have subI {u v:ℝ} (hu:-a≤u) (hv:v≤1) (huv:u≤v) : [[u,v]]⊆[[-a,1]] := by
    rw [uIcc_of_le huv,uIcc_of_le (by linarith)]
    intro x hx; exact ⟨hu.trans hx.1,hx.2.trans hv⟩
  have hDneg := hD.mono_set (subI le_rfl (by norm_num) (by linarith : -a≤0))
  have hDpos := hD.mono_set (subI (by linarith) ha1.le ha.le)
  have hDouter := hD.mono_set (subI (by linarith) le_rfl ha1.le)
  have hDref : IntervalIntegrable (fun x=>D (-x)) volume 0 a := by
    simpa using ((IntervalIntegrable.iff_comp_neg (f:=D) (a:=-a) (b:=0)).mp hDneg).symm
  have hreflect : 0≤∫ x in (0:ℝ)..a, D (-x)+D x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ha.le
    rw [←restrict_Ioo_eq_restrict_Icc,Filter.EventuallyLE,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    have hx0 : 0<x := hx.1
    have hw := degreeTwo_reflect_density x hx
    have hfactor : x^(p-2)-c≤0 := sub_nonpos.mpr
      (Real.rpow_le_rpow hx0.le hx.2.le (by linarith))
    have hA : D (-x)+D x =
       x*(x^(p-2)-c)*((1-x)*degreeTwoWeight (2/3) x-(1+x)*degreeTwoWeight (2/3) (-x)) := by
      unfold D degreeTwoJ degreeTwoSigned
      rw [abs_of_pos hx0, abs_of_neg (neg_neg_of_pos hx0),neg_neg]
      simp only [show (2:ℝ)-2=0 by norm_num,Real.rpow_zero,mul_one]
      ring
    rw [hA]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hfactor) (sub_nonpos.mpr hw)
  have hout : 0<∫ x in a..1,D x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hDouter _ ha1
    intro x hx
    have hx0 := ha.trans hx.1
    have hx1 : x<1 := hx.2
    have hfactor : 0<x^(p-2)-c := sub_pos.mpr (Real.rpow_lt_rpow ha.le hx.1 (by linarith))
    have hW : 0<degreeTwoWeight (2/3) x := by
      unfold degreeTwoWeight
      apply inv_pos.mpr (Real.sqrt_pos.2 _)
      exact mul_pos (sub_pos.mpr hx1) (by linarith)
    have he : D x=x*(x^(p-2)-c)*(1-x)*degreeTwoWeight (2/3) x := by
      unfold D degreeTwoJ degreeTwoSigned
      rw [abs_of_pos hx0]
      simp only [show (2:ℝ)-2=0 by norm_num,Real.rpow_zero,mul_one]
      ring
    rw [he]
    positivity
  rw [intervalIntegral.integral_add hDref hDpos,intervalIntegral.integral_comp_neg,neg_zero] at hreflect
  have htotal : 0<∫ x in -a..1,D x := by
    rw [←intervalIntegral.integral_add_adjacent_intervals hDneg (hDpos.trans hDouter),
      ←intervalIntegral.integral_add_adjacent_intervals hDpos hDouter]
    linarith
  have he : D=(fun x=>(degreeTwoJ p x*degreeTwoWeight (2/3) x)-
    c*(degreeTwoJ 2 x*degreeTwoWeight (2/3) x)) := by funext x; unfold D; ring
  rw [he,intervalIntegral.integral_sub (hi p hp.le) ((hi 2 le_rfl).const_mul c),
    intervalIntegral.integral_const_mul,degreeTwo_J_at_two,mul_zero,sub_zero] at htotal
  exact htotal

theorem degreeTwo_parameter_ge {p : StrictExponent} (hp : 2<(p:ℝ)) {l : ℝ}
    (hform : normalizedExtremizer 2 p=degreeTwoCoeff l) : 2/3≤l := by
  have hl : 0<l := lt_trans (by norm_num) (degreeTwo_extremizer_parameter_pos p hform)
  let S := fun (m t : ℝ)=>degreeTwoSigned p (degreeTwoValue m (Real.cos t))*(1-Real.cos t)
  have hs (m : ℝ) : Continuous (S m) := (degreeTwoSigned_continuous hp.le).comp (by unfold degreeTwoValue; fun_prop) |>.mul (by fun_prop)
  have hJ (m:ℝ) (hm:0<m) :
     (∫ x in 1-2*m..1,degreeTwoJ p x*degreeTwoWeight m x) =
        m*∫ t in (0:ℝ)..Real.pi,S m t := by
    rw [←degreeTwo_arc_cos hm]
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold S degreeTwoJ degreeTwoValue
    ring
  have hzero := degreeTwo_stationarity p hp.le hform
  rw [hJ l hl] at hzero
  have hz := (mul_eq_zero.mp hzero).resolve_left hl.ne'
  have hpos := degreeTwo_J_base_pos hp
  rw [show -(1/3:ℝ)=1-2*(2/3) by norm_num,hJ (2/3) (by norm_num)] at hpos
  have hpos' := pos_of_mul_pos_right hpos (by norm_num : (0:ℝ)≤2/3)
  by_contra! hc
  have hle (t:ℝ) : S (2/3) t≤S l t := by
    have hco := Real.cos_le_one t
    have hval : degreeTwoValue (2/3) (Real.cos t)≤degreeTwoValue l (Real.cos t) := by
      unfold degreeTwoValue
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hco)]
    exact mul_le_mul_of_nonneg_right ((degreeTwoSigned_strictMono hp).monotone hval) (sub_nonneg.mpr hco)
  have hineq := intervalIntegral.integral_mono Real.pi_pos.le ((hs (2/3)).intervalIntegrable (μ:=volume) 0 Real.pi)
    ((hs l).intervalIntegrable (μ:=volume) 0 Real.pi) hle
  linarith

end R552
