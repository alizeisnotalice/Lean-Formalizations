module
public import R572.ActualRealizationParameters
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem cube_bound_linear_small {n d:ℕ} {δ:ℝ} (hδ:0 < δ) (hn:1 ≤ n)
    (hN:1/δ^3 ≤ (n:ℝ)) (hD:(d:ℝ)^3 ≤ n) :
    (d:ℝ) ≤ δ*(n:ℝ) := by
  have hNp:0 < (n:ℝ) := by positivity
  have hN1:1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hδ3:0 < δ^3 := by positivity
  have hh:1 ≤ (n:ℝ)*δ^3 := (div_le_iff₀ hδ3).mp hN
  have h2:1 ≤ δ^3*(n:ℝ)^2 := by
    have H:=mul_le_mul_of_nonneg_left hN1 (show 0 ≤ (n:ℝ)*δ^3 by positivity)
    nlinarith only [hh,H]
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  calc _ ≤ (n:ℝ) := hD
    _ ≤ (δ^3*(n:ℝ)^2)*n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 hNp.le
    _=_ := by ring

theorem exp_inverse_fourth {x:ℝ} (hx:0 < x) : Real.exp (-x) ≤ 24/x^4 := by
  have H:=Real.pow_div_factorial_le_exp x hx.le 4
  norm_num at H
  rw [Real.exp_neg,←one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < x^4)).mpr
  linarith

theorem actual_random_numeric_budget (η:ℝ) (hη:0 < η) :
    ∃ C:ℝ,32 ≤ C ∧ ∃ N:ℕ,256 ≤ N ∧ ∀ n ≥ N,∀ d:ℕ,1 ≤ d → ∀ J:ℝ,0 < J → feasible C n d J → 
      (2:ℝ)^(2*d)*(28*(25/28:ℝ)^(realizeOrder J)+Real.exp (-(5/2048:ℝ)*n))  ≤ 
      (η*realizeRadius n d J)^2 := by
  obtain ⟨C,hC,hRatio⟩:=exponential_ratio_parameter
  let κ:ℝ:=5/2048
  let δ:ℝ:=κ/70
  let A:ℝ:=24/(κ/2)^4
  have hκ:0 < κ := by unfold κ;norm_num
  have hδ:0 < δ := by unfold δ;positivity
  have hA:0 < A := by unfold A;positivity
  obtain ⟨N,hN⟩:=exists_nat_gt (max 256 (max (1/δ^3) ((28+A)/η^2)))
  have hN256:256 ≤ N := by exact_mod_cast (show (256:ℝ) ≤ N from (le_max_left _ _).trans hN.le)
  refine ⟨C,hC,N,hN256,?_⟩
  intro n hn d hd J hJ hF
  have hNn:(N:ℝ) ≤ n := by exact_mod_cast hn
  have hn1:1 ≤ n := by omega
  have hNp:0 < (n:ℝ) := by positivity
  have hN1:1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hNδ:1/δ^3 ≤ (n:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hN.le.trans hNn)
  have hNη:(28+A)/η^2 ≤ (n:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hN.le.trans hNn)
  have hCube:=feasible_cube_bound (by linarith : 1 ≤ C) hn1 hd hJ hF
  have hDsmall:=cube_bound_linear_small hδ hn1 hNδ hCube
  have hRare : (35:ℝ)*d ≤ κ*n/2 := by unfold δ at hDsmall;linarith
  have hExp : (36:ℝ)^d ≤ Real.exp (35*(d:ℝ)) := by
    rw [mul_comm (35:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (35:ℝ)]) _
  have hRat:=hRatio n d hn1 hd J hJ hF
  have hPow1 : (36:ℝ)^d*(25/28:ℝ)^(realizeOrder J) ≤ (n:ℝ)^(-100:ℝ) := by
    calc _ ≤ Real.exp (35*(d:ℝ))*(Real.exp (-100*(d:ℝ))*(n:ℝ)^(-100:ℝ)) :=
        mul_le_mul hExp hRat (by positivity) (by positivity)
      _=Real.exp (-65*(d:ℝ))*(n:ℝ)^(-100:ℝ) := by rw [←mul_assoc,←Real.exp_add];congr 2;ring
      _ ≤ 1*(n:ℝ)^(-100:ℝ) := mul_le_mul_of_nonneg_right (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ (d:ℝ) by positivity])) (by positivity)
      _=_ := by rw [one_mul]
  have hPow2 : (36:ℝ)^d*Real.exp (-κ*n) ≤ Real.exp (-(κ/2)*n) := by
    calc _ ≤ Real.exp (35*(d:ℝ))*Real.exp (-κ*n) := mul_le_mul_of_nonneg_right hExp (by positivity)
      _ ≤ _ := by rw [←Real.exp_add];apply Real.exp_le_exp.mpr;linarith
  have hInvPow : (n:ℝ)^(-100:ℝ) ≤ 1/(n:ℝ)^4 := by
    have hh : (n:ℝ)^(-100:ℝ) ≤ (n:ℝ)^(-4:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    calc _ ≤ (n:ℝ)^(-(4:ℝ)) := hh
      _=_ := by rw [Real.rpow_neg hNp.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,one_div]
  have hInvExp : Real.exp (-(κ/2)*n) ≤ A/(n:ℝ)^4 := by
    have h:=exp_inverse_fourth (show 0 < (κ/2)*(n:ℝ) by positivity)
    rw [←neg_mul,mul_pow] at h
    unfold A
    convert h using 1;ring
  have hBig : (36:ℝ)^d*(28*(25/28:ℝ)^(realizeOrder J)+Real.exp (-κ*n)) ≤ η^2/(n:ℝ)^3 := by
    rw [mul_add]
    calc _=28*((36:ℝ)^d*(25/28:ℝ)^(realizeOrder J))+(36:ℝ)^d*Real.exp (-κ*n) := by ring
      _ ≤ 28*(n:ℝ)^(-100:ℝ)+Real.exp (-(κ/2)*n) :=
        add_le_add (mul_le_mul_of_nonneg_left hPow1 (by norm_num)) hPow2
      _ ≤ 28*(1/(n:ℝ)^4)+A/(n:ℝ)^4 := add_le_add (mul_le_mul_of_nonneg_left hInvPow (by norm_num)) hInvExp
      _=(28+A)/(n:ℝ)^4 := by ring
      _ ≤ η^2/(n:ℝ)^3 := by
        have h1 := (div_le_iff₀ (by positivity : 0 < η^2)).mp hNη
        have he:η^2/(n:ℝ)^3 = ((n:ℝ)*η^2)/(n:ℝ)^4 := by field_simp
        rw [he];exact div_le_div_of_nonneg_right h1 (by positivity)
  have hsL:1/(n:ℝ) ≤ realizeScale n J :=
    (feasible_scale_bounds hC (by omega : 256 ≤ n) hd hJ hF).2.2.1
  have hs:(0:ℝ) ≤ realizeScale n J := by unfold realizeScale;positivity
  have hs3 : 1/(n:ℝ)^3 ≤ (realizeScale n J)^3 := by
    have H:=pow_le_pow_left₀ (by positivity : 0 ≤ 1/(n:ℝ)) hsL 3
    rwa [div_pow,one_pow] at H
  rw [mul_pow,realizeRadius_sq (by omega) hJ,←mul_div_assoc]
  have h9:0 < (9:ℝ)^d := by positivity
  apply (le_div_iff₀ h9).mpr
  -- Multiplying the required bound by 9^d gives precisely the combined rate.
  calc ((2:ℝ)^(2*d)*(28*(25/28:ℝ)^(realizeOrder J)+Real.exp (-(5/2048:ℝ)*n)))*(9:ℝ)^d =
      (36:ℝ)^d*(28*(25/28:ℝ)^(realizeOrder J)+Real.exp (-κ*n)) := by
        rw [pow_mul,show (2:ℝ)^2=4 by norm_num]
        change _=(36:ℝ)^d*(28*(25/28:ℝ)^(realizeOrder J)+Real.exp (-(5/2048:ℝ)*n))
        rw [show (36:ℝ)=(4:ℝ)*9 by norm_num,mul_pow];ring
  -- final algebra is discharged through explicit normalization below
    _ ≤ η^2/(n:ℝ)^3 := hBig
    _ ≤ η^2*(realizeScale n J)^3 := by rw [div_eq_mul_inv];simpa only [one_div] using mul_le_mul_of_nonneg_left hs3 (sq_nonneg η)

end R572
