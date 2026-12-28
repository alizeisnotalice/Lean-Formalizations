module
public import R552.ActualComparisonNumerics
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Real

def angleFactor (θ : ℝ) : ℝ := if θ=0 then 1 else θ/Real.sin θ

theorem angleFactor_nonnegative {θ : ℝ} (hθ : 0≤θ) (hθ' : θ<Real.pi) :
    0≤angleFactor θ := by
  unfold angleFactor
  split
  · norm_num
  · exact div_nonneg hθ (Real.sin_nonneg_of_nonneg_of_le_pi hθ hθ'.le)

theorem angleFactor_upper {θ T : ℝ} (hθ : 0≤θ) (hθT : θ≤T) (hT : 0≤T) (hT2 : T^2<6) :
    angleFactor θ≤(1-T^2/6)⁻¹ := by
  have hD : 0<1-T^2/6 := by linarith
  have hD1 : 1-T^2/6≤1 := by nlinarith [sq_nonneg T]
  by_cases h : θ=0
  · rw [angleFactor,if_pos h]
    exact (one_le_inv₀ hD).mpr hD1
  · have hp : 0<θ := lt_of_le_of_ne hθ (Ne.symm h)
    have hs := Real.sin_gt_sub_cube hp
    have hsq := mul_self_le_mul_self hθ hθT
    have hlow : θ*(1-T^2/6)≤Real.sin θ := by
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hsq (by norm_num : 0≤(6:ℝ))) 1) hθ
      nlinarith
    have hsin : 0<Real.sin θ := (mul_pos hp hD).trans_le hlow
    rw [angleFactor,if_neg h,←one_div,div_le_div_iff₀ hsin hD]
    simpa using hlow

def smallExponentError (B θ : ℝ) := B*Real.sqrt (1+B^2)/(1+B)*angleFactor θ

theorem errorAmplitude_mono {B C : ℝ} (hB : 0≤B) (hBC : B≤C) :
    B*Real.sqrt (1+B^2)/(1+B)≤C*Real.sqrt (1+C^2)/(1+C) := by
  have hC : 0≤C := hB.trans hBC
  have hfrac : B/(1+B)≤C/(1+C) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hs : Real.sqrt (1+B^2)≤Real.sqrt (1+C^2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self hB hBC])
  calc _= (B/(1+B))*Real.sqrt (1+B^2) := by ring
    _≤ (C/(1+C))*Real.sqrt (1+C^2) :=
      mul_le_mul hfrac hs (Real.sqrt_nonneg _) (by positivity)
    _=_ := by ring

theorem small_error_large_dimension {d B θ : ℝ} (hd : 4≤d) (hB : 0≤B)
    (hbound : B≤(133/125:ℝ)/(d*(d+1))) (hθ : 0≤θ) (hθ' : θ≤83/100) :
    smallExponentError B θ<(121/100:ℝ)/(d*(d+1)) := by
  let D := d*(d+1)
  have hD : 0<D := by dsimp [D]; positivity
  have h20 : 20≤D := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0≤d+5 by linarith)]
  have hBmax : B≤(133/2500:ℝ) := hbound.trans (by
    apply (div_le_iff₀ hD).mpr
    nlinarith)
  have hBsq : B^2≤(133/2500:ℝ)^2 := by simpa only [pow_two] using mul_self_le_mul_self hB hBmax
  have hs : Real.sqrt (1+B^2)≤(201/200:ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hb1 : B*Real.sqrt (1+B^2)≤(107/100:ℝ)/D := by
    refine (mul_le_mul hbound hs (Real.sqrt_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hD.le
  have hfrac : B*Real.sqrt (1+B^2)/(1+B)≤(107/100:ℝ)/D := by
    apply (div_le_self (by positivity) (by linarith)).trans hb1
  have hang := angleFactor_upper hθ hθ' (by norm_num : 0≤(83/100:ℝ)) (by norm_num : (83/100:ℝ)^2<6)
  unfold smallExponentError
  refine (mul_le_mul hfrac hang (angleFactor_nonnegative hθ (by linarith [Real.pi_gt_three])) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div]
  apply div_lt_div_of_pos_right _ hD
  norm_num

theorem small_error_large_dimension_lower {d : ℝ} (hd : 4≤d) :
    (121/100:ℝ)/(d*(d+1))<(1-1/(2*(d+1)^2))/(3*(d+1)) := by
  have hdp : 0<d := by linarith
  have hdp1 : 0<d+1 := by linarith
  have hsmall : 1/(2*(d+1)^2)≤(1/50:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<2*(d+1)^2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0≤d+6 by linarith)]
  have hbig : (121/100:ℝ)/d≤121/400 := by
    calc _ ≤ (121/100:ℝ)/4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
         _ = _ := by norm_num
  rw [show (121/100:ℝ)/(d*(d+1))=((121/100:ℝ)/d)/(d+1) by field_simp [hdp.ne',hdp1.ne'] <;> ring,
    show (1-1/(2*(d+1)^2))/(3*(d+1))=((1-1/(2*(d+1)^2))/3)/(d+1) by field_simp [hdp.ne',hdp1.ne'] <;> ring]
  apply div_lt_div_of_pos_right _ hdp1
  linarith

theorem small_error_d3_case_one {B θ : ℝ} (hB : 0≤B) (hB' : B≤101/1000)
    (hθ : 0≤θ) (hθ' : θ≤(1101/1000)*Real.pi/(19/5)) :
    smallExponentError B θ<(269/2500:ℝ) := by
  let T : ℝ := (1101/1000)*(22/7)/(19/5)
  have ht : θ≤T := le_trans hθ' (by dsimp [T]; linarith [Real.pi_lt_d4])
  have ha := angleFactor_upper hθ ht (by norm_num [T]) (by norm_num [T])
  have hs : Real.sqrt (1+(101/1000:ℝ)^2)≤(102/101:ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hamp : B*Real.sqrt (1+B^2)/(1+B)≤(102/1000:ℝ)/(1101/1000) := by
    refine (errorAmplitude_mono hB hB').trans ?_
    have hmul : (101/1000:ℝ)*Real.sqrt (1+(101/1000:ℝ)^2)≤102/1000 := (mul_le_mul_of_nonneg_left hs (by norm_num)).trans (by norm_num)
    convert div_le_div_of_nonneg_right hmul (by norm_num : 0≤(1101/1000:ℝ)) using 1 <;> norm_num
  unfold smallExponentError
  refine (mul_le_mul hamp ha (angleFactor_nonnegative hθ (by dsimp [T] at ht; linarith [Real.pi_gt_three]))
    (by positivity)).trans_lt ?_
  norm_num [T]

theorem small_error_d3_case_two {B θ : ℝ} (hB : 0≤B) (hB' : B≤86/1000)
    (hθ : 0≤θ) (hθ' : θ≤(1086/1000)*Real.pi/3) :
    smallExponentError B θ<(511/5000:ℝ) := by
  let T : ℝ := (1086/1000)*(22/7)/3
  have ht : θ≤T := le_trans hθ' (by dsimp [T]; linarith [Real.pi_lt_d4])
  have ha := angleFactor_upper hθ ht (by norm_num [T]) (by norm_num [T])
  have hs : Real.sqrt (1+(86/1000:ℝ)^2)≤(87/86:ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hamp : B*Real.sqrt (1+B^2)/(1+B)≤(87/1000:ℝ)/(1086/1000) := by
    refine (errorAmplitude_mono hB hB').trans ?_
    have hmul : (86/1000:ℝ)*Real.sqrt (1+(86/1000:ℝ)^2)≤87/1000 := (mul_le_mul_of_nonneg_left hs (by norm_num)).trans (by norm_num)
    convert div_le_div_of_nonneg_right hmul (by norm_num : 0≤(1086/1000:ℝ)) using 1 <;> norm_num
  unfold smallExponentError
  refine (mul_le_mul hamp ha (angleFactor_nonnegative hθ (by dsimp [T] at ht; linarith [Real.pi_gt_three]))
    (by positivity)).trans_lt ?_
  norm_num [T]

theorem small_error_d3_ten_term_lower :
    (1079/10000:ℝ)< (2/1.708)*
      ∑ k∈Finset.range 10, (2/(4*((k+1:ℕ):ℝ)^2-1))*
        (1/(8*((k+1:ℕ):ℝ))-(1/3+0.172)*6/(8*((k+1:ℕ):ℝ))^3) := by
  norm_num [Finset.sum_range_succ]

end R552
