module
public import R552.ActualDegreeTwoParameter
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Interval

def degreeTwoHInt (p l : ℝ) := ∫ x in (0:ℝ)..1,degreeTwoH p x*degreeTwoWeight l x
def degreeTwoBInt (p l : ℝ) := ∫ x in (0:ℝ)..1,((1-x)*degreeTwoH p x)*degreeTwoWeight l x
def degreeTwoMInt (p l : ℝ) := ∫ x in (0:ℝ)..1,degreeTwoM p x*degreeTwoWeight l x

theorem degreeTwoH_cont {p:ℝ} (hp:2≤p) : Continuous (degreeTwoH p) :=
    (Real.continuous_rpow_const (by linarith : 0≤p-1)).mul (continuous_const.sub continuous_id)
theorem degreeTwoM_cont {p:ℝ} (hp:2≤p) : Continuous (degreeTwoM p) :=
    Real.continuous_rpow_const (by linarith : 0≤p)
theorem degreeTwoB_cont {p:ℝ} (hp:2≤p) : Continuous (fun x => (1-x)*degreeTwoH p x) :=
    (continuous_const.sub continuous_id).mul (degreeTwoH_cont hp)

theorem degreeTwoM_eq_xH {p x : ℝ} (hp:2≤p) (hx:0<x) :
    (1-x)*degreeTwoM p x=x*degreeTwoH p x := by
  unfold degreeTwoM degreeTwoH
  rw [show p=(p-1)+1 by ring,Real.rpow_add_one hx.ne']
  rw [show p-1+1-1=p-1 by ring]
  ring

theorem degreeTwoJ_pos_eq_H {p x:ℝ} (hp:2≤p) (hx:0<x) :
    degreeTwoJ p x=degreeTwoH p x := by
  unfold degreeTwoJ degreeTwoSigned degreeTwoH
  rw [abs_of_pos hx,mul_comm x,←Real.rpow_add_one hx.ne']
  congr 1; ring

theorem degreeTwoHInt_pos {p l:ℝ} (hp:2≤p) (hl:1/2<l) :
    0<degreeTwoHInt p l := by
  unfold degreeTwoHInt
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (degreeTwo_positive_integrable hl (degreeTwoH_cont hp).continuousOn) _ zero_lt_one
  intro x hx
  unfold degreeTwoH degreeTwoWeight
  have h1 : 0<1-x := sub_pos.mpr hx.2
  have h2 : 0<x+2*l-1 := by linarith [hx.1]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) h1) (inv_pos.mpr (Real.sqrt_pos.2 (mul_pos h1 h2)))

theorem degreeTwo_weight_nonneg (l x:ℝ) : 0≤degreeTwoWeight l x := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem degreeTwo_M_bound {p l:ℝ} (hp:2≤p) (hl:2/3≤l) :
    (2*p-3/4)*degreeTwoHInt p l≤degreeTwoMInt p l := by
  have hl' : 1/2<l := lt_of_lt_of_le (by norm_num) hl
  let F := fun x => (p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x)*degreeTwoWeight l x
  have hF : IntervalIntegrable F volume 0 1 := degreeTwo_positive_integrable hl' (f:=fun x=>p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x) (by
    apply ContinuousOn.sub
    · exact continuousOn_const.mul (degreeTwoH_cont hp).continuousOn
    · apply ContinuousOn.mul _ (degreeTwoM_cont hp).continuousOn
      apply ContinuousOn.div <;> try fun_prop
      intro x hx; linarith [hx.1])
  have hH := degreeTwo_positive_integrable hl' (degreeTwoH_cont hp).continuousOn
  have hM := degreeTwo_positive_integrable hl' (degreeTwoM_cont hp).continuousOn
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (((hH.const_mul (2*p-3/4)).sub hM)) (hF.const_mul 2) (fun x hx => by
      have hx0 := hx.1
      have hx1 := hx.2
      have hden : 0<x+2*l-1 := by linarith
      have hratio : x/(x+2*l-1)≤3/4 := (div_le_iff₀ hden).2 (by linarith)
      have hH0 : 0≤degreeTwoH p x := mul_nonneg (Real.rpow_nonneg hx0.le _) (sub_nonneg.mpr hx1.le)
      have h := mul_le_mul_of_nonneg_right hratio hH0
      have hId : 2*(p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x)=
          (2*p-x/(x+2*l-1))*degreeTwoH p x-degreeTwoM p x := by
        have hh := degreeTwoM_eq_xH hp hx0
        field_simp [hden.ne']
        nlinarith
      change (2*p-3/4)*(degreeTwoH p x*degreeTwoWeight l x)-degreeTwoM p x*degreeTwoWeight l x≤2*F x
      unfold F
      have hle : (2*p-3/4)*degreeTwoH p x-degreeTwoM p x ≤ 2*(p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x) := by
        rw [hId]; nlinarith
      calc
       _ = ((2*p-3/4)*degreeTwoH p x-degreeTwoM p x)*degreeTwoWeight l x := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hle (degreeTwo_weight_nonneg l x) |>.trans_eq (by ring))
  rw [intervalIntegral.integral_sub (hH.const_mul _) hM,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    show (∫ x in (0:ℝ)..1,F x)=0 from degreeTwo_IBP_first hp hl',mul_zero] at h
  unfold degreeTwoHInt degreeTwoMInt
  linarith

theorem degreeTwo_B_bound {p l:ℝ} (hp:2≤p) (hl:1/2<l) :
    3/(2*p+3)*degreeTwoHInt p l≤degreeTwoBInt p l := by
  let F := fun x => (p*(1-x)*degreeTwoH p x-(1+l/(x+2*l-1))*(1-x)*degreeTwoM p x)*degreeTwoWeight l x
  have hF : IntervalIntegrable F volume 0 1 := degreeTwo_positive_integrable hl (f:=fun x=>p*(1-x)*degreeTwoH p x-(1+l/(x+2*l-1))*(1-x)*degreeTwoM p x) (by
    apply ContinuousOn.sub
    · exact (continuousOn_const.mul (by fun_prop)).mul (degreeTwoH_cont hp).continuousOn
    · apply ContinuousOn.mul _ (degreeTwoM_cont hp).continuousOn
      apply ContinuousOn.mul _ (by fun_prop)
      apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div <;> try fun_prop
      intro x hx; linarith [hx.1])
  have hH := degreeTwo_positive_integrable hl (degreeTwoH_cont hp).continuousOn
  have hB := degreeTwo_positive_integrable hl (degreeTwoB_cont hp).continuousOn
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hF
    (((hB.const_mul (p+3/2)).sub (hH.const_mul (3/2)))) (fun x hx => by
      have hx0 := hx.1
      have hx1 := hx.2
      have hden : 0<x+2*l-1 := by linarith
      have hratio : (1/2:ℝ)≤l/(x+2*l-1) := (le_div_iff₀ hden).2 (by linarith)
      have hM0 : 0≤(1-x)*degreeTwoM p x := mul_nonneg (sub_nonneg.mpr hx1.le) (Real.rpow_nonneg hx0.le _)
      have hh := mul_le_mul_of_nonneg_right (show (3/2:ℝ)≤1+l/(x+2*l-1) by linarith) hM0
      have hId := degreeTwoM_eq_xH hp hx0
      have hle : p*(1-x)*degreeTwoH p x-(1+l/(x+2*l-1))*(1-x)*degreeTwoM p x≤
            (p+3/2)*(1-x)*degreeTwoH p x-3/2*degreeTwoH p x := by nlinarith
      change F x≤(p+3/2)*(((1-x)*degreeTwoH p x)*degreeTwoWeight l x)-3/2*(degreeTwoH p x*degreeTwoWeight l x)
      unfold F
      calc
        _≤ _ := mul_le_mul_of_nonneg_right hle (degreeTwo_weight_nonneg l x)
        _ = _ := by ring)
  rw [show (∫ x in (0:ℝ)..1,F x)=0 from degreeTwo_IBP_second hp hl,
    intervalIntegral.integral_sub (hB.const_mul _) (hH.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold degreeTwoBInt degreeTwoHInt
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<2*p+3)]
  linarith

end R552
