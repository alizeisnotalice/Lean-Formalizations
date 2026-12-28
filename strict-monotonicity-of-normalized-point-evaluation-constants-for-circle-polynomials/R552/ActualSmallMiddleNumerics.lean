module
public import R552.ActualSmallMiddleHorizontal
public import R552.ActualSmallExponentNumericalBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

theorem smallForwardSlope_range (n:ℕ) (p:StrictExponent) (hp:(p:ℝ)<2) :
    2*Real.pi/(n+2:ℝ)≤smallForwardSlope n p ∧ smallForwardSlope n p≤2*Real.pi/(n+1:ℝ) := by
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  have hP1 : 0<toothSlope n p := toothSlope_pos n p
  unfold smallForwardSlope
  constructor
  · rw [div_le_div_iff₀ (by positivity) hP1]
    unfold toothSlope
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr p.2.le)]
  · rw [div_le_div_iff₀ hP1 (by positivity)]
    unfold toothSlope
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp.le)]

theorem smallMiddleB_capacity {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallMiddleB n p≤(4*Real.log (Real.pi/2))/((n+1:ℝ)*(p:ℝ)*((n:ℝ)*p+2)*(1-Real.cos (smallForwardScale n*smallMiddleX n))) := by
  have h := actual_tooth_capacity_displacement_bound (by omega : 0<n) p hp.le
  change smallForwardC n p≤_ at h
  have hA:=smallMiddle_angle_bounds hn
  have HC:=Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/2 by positivity) hA.2 hA.1
  rw [Real.cos_pi_div_two] at HC
  have hD:0<1-Real.cos (smallForwardScale n*smallMiddleX n) := by linarith
  have hp0:0<(p:ℝ) := by linarith [p.2]
  unfold smallMiddleB
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (smallForwardScale_pos n).le) hD.le).trans_eq ?_
  unfold smallForwardScale
  field_simp [Real.pi_ne_zero,hp0.ne',hD.ne',show ((n:ℝ)+1)≠0 by positivity,
    show ((n:ℝ)*p+2)≠0 by positivity] <;> ring

theorem smallMiddle_angle_large {n:ℕ} (hn:3≤n) :
    (17/10:ℝ)≤1-Real.cos (smallForwardScale n*smallMiddleX n) := by
  have hJ:3*(n+1)≤8*((n+1)/2) := by omega
  have H : (3:ℝ)*(n+1)≤8*(((n+1)/2:ℕ):ℝ) := by exact_mod_cast hJ
  have h:3*Real.pi/4≤smallForwardScale n*smallMiddleX n := by
    unfold smallForwardScale smallMiddleX actual_middle_node
    simp only
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left H Real.pi_pos.le]
  have H' := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤3*Real.pi/4)
    (smallMiddle_angle_bounds (by omega)).2 h
  have hC:Real.cos (3*Real.pi/4)= -(Real.sqrt 2/2) := by
    rw [show 3*Real.pi/4=Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four]
  rw [hC] at H'
  have hS: (7/5:ℝ)≤Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

theorem smallMiddleB_large_bound {n:ℕ} (hn:3≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallMiddleB n p≤(133/125:ℝ)/((n+1:ℝ)*(n+2)) := by
  have hD:=smallMiddle_angle_large hn
  have hp1:=p.2.le
  have hn0:0≤(n:ℝ) := by positivity
  have hp0:0<(p:ℝ) := by linarith
  let c:=1-Real.cos (smallForwardScale n*smallMiddleX n)
  have hc:0<c := by dsimp [c]; linarith
  have h1: (n+2:ℝ)≤(p:ℝ)*((n:ℝ)*p+2) := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hp1),mul_nonneg hn0 (sq_nonneg ((p:ℝ)-1))]
  have h2:0<(n+1:ℝ)*(n+2) := by positivity
  have h3: (17/10:ℝ)*((n+1:ℝ)*(n+2))≤(n+1:ℝ)*p*((n:ℝ)*p+2)*c := by
    calc
      _≤((n+1:ℝ)*(p*((n:ℝ)*p+2)))*(17/10) := by
        have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (show 0≤(n+1:ℝ) by positivity)) (by norm_num : 0≤(17/10:ℝ))
        nlinarith
      _≤_ := by
        have H := mul_le_mul_of_nonneg_left (show (17/10:ℝ)≤c from hD) (show 0≤(n+1:ℝ)*(p*((n:ℝ)*p+2)) by positivity)
        nlinarith
  have hb := smallMiddleB_capacity (by omega : 2≤n) p hp
  have hlu := actual_log_pi_half_upper
  refine hb.trans ?_
  calc _≤(4*(113/250:ℝ))/((n+1:ℝ)*p*((n:ℝ)*p+2)*c) := by gcongr
    _≤(4*(113/250:ℝ))/((17/10)*((n+1:ℝ)*(n+2))) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    _≤_ := by rw [div_le_div_iff₀ (by positivity) h2]; nlinarith

theorem smallMiddleθ_large_bound {n:ℕ} (hn:3≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallMiddleθ n p≤83/100 := by
  have hn4:4≤(n+1:ℝ) := by exact_mod_cast (show 4≤n+1 by omega)
  have hB:=smallMiddleB_large_bound hn p hp
  have hB0:=smallMiddleB_nonnegative (by omega : 2≤n) p hp
  have hD:20≤(n+1:ℝ)*(n+2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hn4) (show 0≤(n+1:ℝ)+5 by positivity)]
  have hB1:smallMiddleB n p≤133/2500 := hB.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hs := (smallForwardSlope_range n p hp).2
  have hs' : smallForwardSlope n p≤11/7 := hs.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4])
  have hJ:=smallMiddleX_bounds (by omega : 2≤n)
  unfold smallMiddleθ
  calc
    _≤(11/7:ℝ)*(1/2)*(1+133/2500) :=
      mul_le_mul (mul_le_mul hs' hJ.2.2 (sub_nonneg.mpr hJ.2.1) (by norm_num))
        (add_le_add le_rfl hB1) (by linarith) (by positivity)
    _≤_ := by norm_num

end R552
