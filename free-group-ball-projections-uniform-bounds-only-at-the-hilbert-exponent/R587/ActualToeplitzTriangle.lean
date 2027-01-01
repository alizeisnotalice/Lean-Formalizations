module
public import Mathlib
@[expose] public section
noncomputable section
namespace R587
open Finset
open scoped BigOperators

/-- The exact number of entries of a k-by-k matrix on diagonal b. -/
def toeplitzMultiplicity (k:ℕ)(b:ℤ):ℤ:=max 0 ((k:ℤ)-|b|)

def toeplitzWeight (k:ℕ)(b:ℤ):ℝ:=(toeplitzMultiplicity k b:ℝ)/k

theorem toeplitzMultiplicity_nonneg (k:ℕ)(b:ℤ):0≤toeplitzMultiplicity k b:=le_max_left ..

theorem toeplitzMultiplicity_le (k:ℕ)(b:ℤ):toeplitzMultiplicity k b≤k:=by
  unfold toeplitzMultiplicity
  exact max_le (by positivity) (by linarith [abs_nonneg b])

theorem toeplitzWeight_nonneg (k:ℕ)(b:ℤ):0≤toeplitzWeight k b:=
  div_nonneg (by exact_mod_cast toeplitzMultiplicity_nonneg k b) (by positivity)

theorem toeplitzWeight_le_one {k:ℕ}(hk:0<k)(b:ℤ):toeplitzWeight k b≤1:=by
  unfold toeplitzWeight
  exact (div_le_iff₀ (by exact_mod_cast hk)).mpr (by
    simpa using (show (toeplitzMultiplicity k b:ℝ)≤k by exact_mod_cast toeplitzMultiplicity_le k b))

theorem toeplitzWeight_zero {k:ℕ}{b:ℤ}(hb:(k:ℤ)≤|b|):toeplitzWeight k b=0:=by
  unfold toeplitzWeight toeplitzMultiplicity
  rw [max_eq_left (sub_nonpos.mpr hb)]
  simp

theorem toeplitzWeight_formula {k:ℕ}(hk:0<k)(b:ℤ):
    toeplitzWeight k b=max 0 (1-|((b:ℤ):ℝ)|/k):=by
  unfold toeplitzWeight toeplitzMultiplicity
  push_cast
  rw [←max_div_div_right (by positivity),zero_div,sub_div,div_self (by exact_mod_cast hk.ne')]
  
/-- The exact discrete slopes; the endpoints are deliberately integer. -/
theorem toeplitzSlope_int {k:ℕ}(hk:0<k)(b:ℤ):
    toeplitzMultiplicity k b-toeplitzMultiplicity k (b-1)=
      if -(k:ℤ)<b ∧ b≤0 then 1 else if 0<b ∧ b≤k then -1 else 0:=by
  unfold toeplitzMultiplicity
  by_cases hb:b≤0
  · rw [abs_of_nonpos hb,abs_of_nonpos (by omega: b-1≤0)]
    split_ifs with h₁ h₂
    · rw [max_eq_right (by omega),max_eq_right (by omega)];omega
    · omega
    · rw [max_eq_left (by omega),max_eq_left (by omega)];omega
  · have hb':0<b:=by omega
    rw [abs_of_nonneg hb'.le,abs_of_nonneg (by omega:0≤b-1)]
    split_ifs with h₁ h₂
    · omega
    · rw [max_eq_right (by omega),max_eq_right (by omega)];omega
    · rw [max_eq_left (by omega),max_eq_left (by omega)];omega

def toeplitzSlope (k:ℕ)(b:ℤ):ℝ:=toeplitzWeight k b-toeplitzWeight k (b-1)

theorem toeplitzSlope_formula {k:ℕ}(hk:0<k)(b:ℤ):
    toeplitzSlope k b=(if -(k:ℤ)<b ∧ b≤0 then 1 else if 0<b ∧ b≤k then -1 else 0)/(k:ℝ):=by
  unfold toeplitzSlope toeplitzWeight
  rw [←sub_div]
  congr 1
  exact_mod_cast toeplitzSlope_int hk b

theorem toeplitzSlope_abs {k:ℕ}(hk:0<k)(b:ℤ):|toeplitzSlope k b|≤1/(k:ℝ):=by
  rw [toeplitzSlope_formula hk,abs_div,abs_of_pos (by exact_mod_cast hk:0<(k:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split_ifs <;> norm_num

/-- The three true slope corners of the triangle, with signs. -/
theorem toeplitzSlope_delta {k:ℕ}(hk:0<k)(b:ℤ):
    toeplitzSlope k b-toeplitzSlope k (b-1)=
      ((if b=-(k:ℤ)+1 then (1:ℝ) else 0) -
       (if b=1 then 2 else 0) + (if b=(k:ℤ)+1 then 1 else 0))/(k:ℝ):=by
  rw [toeplitzSlope_formula hk,toeplitzSlope_formula hk,←sub_div]
  congr 1
  split_ifs <;> norm_num <;> omega
