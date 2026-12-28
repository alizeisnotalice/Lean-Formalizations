module
public import R552.ActualSmallMiddleNumerics
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

theorem smallMiddleX_two : smallMiddleX 2=1 := by norm_num [smallMiddleX,actual_middle_node]
theorem smallMiddleB_two_capacity (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallMiddleB 2 p≤(4*(113/250:ℝ))/( (9/2)*(p:ℝ)*(2*p+2)) := by
  have H := smallMiddleB_capacity (by norm_num : 2≤2) p hp
  rw [smallMiddleX_two,smallForwardScale] at H
  norm_num at H
  have hc : Real.cos (2*Real.pi/3)=-(1/2:ℝ) := by rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  rw [hc] at H
  have hp0:0<(p:ℝ) := by linarith [p.2]
  refine H.trans ?_
  rw [show 3*(p:ℝ)*(2*p+2)*(1- -(1/2))=(9/2)*(p:ℝ)*(2*p+2) by ring]
  gcongr
  exact actual_log_pi_half_upper.le

theorem smallMiddleθ_two (p:StrictExponent) :
    smallMiddleθ 2 p=(Real.pi/(2+2/(p:ℝ)))*(1+smallMiddleB 2 p) := by
  unfold smallMiddleθ smallForwardSlope toothSlope
  rw [smallMiddleX_two]
  norm_num
  have hp0:0<(p:ℝ) := by linarith [p.2]
  field_simp [hp0.ne',show 1+(p:ℝ)≠0 by positivity,show 2+(p:ℝ)*2≠0 by positivity]
  <;> (try ring) <;> tauto

theorem smallMiddleBθ_two_cases (p:StrictExponent) (hp:(p:ℝ)<2) :
    (smallMiddleB 2 p≤101/1000 ∧ smallMiddleθ 2 p≤(1101/1000)*Real.pi/(19/5)) ∨
    (smallMiddleB 2 p≤86/1000 ∧ smallMiddleθ 2 p≤(1086/1000)*Real.pi/3) := by
  have hB:=smallMiddleB_two_capacity p hp
  have hp1:=p.2.le
  have hp0:0<(p:ℝ):=by linarith
  have hb0:=smallMiddleB_nonnegative (by norm_num : 2≤2) p hp
  rw [smallMiddleθ_two]
  by_cases h : (19/5:ℝ)≤2+2/(p:ℝ)
  · left
    have hB' : smallMiddleB 2 p≤101/1000 := hB.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (show 0≤(p:ℝ)+2 by positivity)])
    refine ⟨hB',?_⟩
    have hS := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : 0<(19/5:ℝ)) h
    calc _≤(Real.pi/(19/5))*(1101/1000) := mul_le_mul hS (by linarith) (by linarith) (by positivity)
      _=_ := by ring
  · right
    have hQ : (10/9:ℝ)<p := by
      have H:2/(p:ℝ)<9/5 := by linarith
      have H':2<(9/5)*(p:ℝ) := (div_lt_iff₀ hp0).mp H
      linarith
    have hB' : smallMiddleB 2 p≤86/1000 := hB.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hQ.le) (show 0≤(p:ℝ)+10/9 by positivity)])
    have hD : (3:ℝ)≤2+2/(p:ℝ) := by have H:1≤2/(p:ℝ) := (le_div_iff₀ hp0).mpr (by linarith); linarith
    refine ⟨hB',?_⟩
    have hS:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : 0<(3:ℝ)) hD
    calc _≤(Real.pi/3)*(1086/1000) := mul_le_mul hS (by linarith) (by linarith) (by positivity)
      _=_ := by ring

theorem smallMiddleθ_small {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) : smallMiddleθ n p<Real.pi/2 := by
  by_cases he:n=2
  · rw [he]
    rcases smallMiddleBθ_two_cases p hp with H|H
    · exact H.2.trans_lt (by nlinarith [Real.pi_pos])
    · exact H.2.trans_lt (by nlinarith [Real.pi_pos])
  · exact (smallMiddleθ_large_bound (by omega) p hp).trans_lt (by linarith [Real.pi_gt_three])

theorem smallMiddleError_two (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallExponentError (smallMiddleB 2 p) (smallMiddleθ 2 p)<1079/10000 := by
  have hB0:=smallMiddleB_nonnegative (by norm_num : 2≤2) p hp
  have hθ:=smallMiddleθ_nonnegative (by norm_num : 2≤2) p hp
  rcases smallMiddleBθ_two_cases p hp with H|H
  · exact (small_error_d3_case_one hB0 H.1 hθ H.2).trans (by norm_num)
  · exact (small_error_d3_case_two hB0 H.1 hθ H.2).trans (by norm_num)

end R552
