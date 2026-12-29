module
public import R532.ActualAnnularCubicBroad

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

theorem cubic_error_sum (S:Finset ℕ)(m ζ ε C:ℝ)(hm:1≤m)(hζ:0<ζ)(hε:0<ε)
    (hε1:ε<1/20)(hζε:ζ≤ε/10000)(hC:0<C)(T:ℕ→ℝ)(hT:∀j∈S,4*Real.sqrt m/C≤T j)
    (hW:∀j∈S,(m^4)^(-100:ℝ)≤annularFreqWidth j):
    ∑j∈S,(annularFreqWidth j)^(-ζ)*(T j)^(-20:ℝ)≤
      (4/C)^(-20:ℝ)/(1-(2:ℝ)^(-ζ))*m^(2/3+ε-1):=by
  have hm0:0<m:=by linarith
  have hb:0<4*Real.sqrt m/C:=by positivity
  have H:=annular_inverse_width_sum S ((m^4)^(-100:ℝ)) ζ (by positivity) hζ hW
  have hDen:0<1-(2:ℝ)^(-ζ):=by
    have h:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num:1<(2:ℝ)) (by linarith: -ζ<0)
    linarith
  have he:((m^4)^(-100:ℝ))^(-ζ)=m^(400*ζ):=by
    rw[←Real.rpow_natCast_mul hm0.le,←Real.rpow_mul hm0.le]
    congr 1
    push_cast
    ring
  rw[he] at H
  have hPow:(4*Real.sqrt m/C)^(-20:ℝ)=(4/C)^(-20:ℝ)*m^(-10:ℝ):=by
    rw[show 4*Real.sqrt m/C=(4/C)*Real.sqrt m by ring,Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow,←Real.rpow_mul hm0.le]
    congr 1
    norm_num
  calc
    _≤∑j∈S,(annularFreqWidth j)^(-ζ)*(4*Real.sqrt m/C)^(-20:ℝ):=by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb (hT j hj) (by norm_num))  (Real.rpow_nonneg (annularFreqWidth_pos j).le _)
    _=(∑j∈S,(annularFreqWidth j)^(-ζ))*(4*Real.sqrt m/C)^(-20:ℝ):= (Finset.sum_mul ..).symm
    _≤(m^(400*ζ)/(1-(2:ℝ)^(-ζ)))*(4*Real.sqrt m/C)^(-20:ℝ):=
      mul_le_mul_of_nonneg_right H (by positivity)
    _=(4/C)^(-20:ℝ)/(1-(2:ℝ)^(-ζ))*m^(400*ζ-10):=by
      rw[hPow,show (400*ζ-10:ℝ)=400*ζ+(-10) by ring,Real.rpow_add hm0]
      ring
    _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) (div_nonneg (Real.rpow_nonneg (by positivity) _) hDen.le)

end
end R532
