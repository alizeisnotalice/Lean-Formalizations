module
public import R532.ActualAnnularNarrowMass

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section

/-- Exact scalar reduction of the broad cubic coefficient to the
original broad loss K^(D/2), uniformly for K≥1. -/
theorem annular_broad_A_bound (K D Cb W B:ℝ)(hK:1≤K)(hD:0≤D)(hCb:0<Cb)(hW:0≤W)(hB:0≤B):
    2*Real.pi*(2*W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B≤
      (2*Real.pi*(2*W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*B)*K^(D/2):=by
  have hK0:0<K:=by linarith
  have hPi:0≤2*Real.pi:=Real.two_pi_pos.le
  have hLow:K^(-13:ℝ)≤K^(D*(3/2)):=
    Real.rpow_le_rpow_of_exponent_le hK (by nlinarith)
  have hInner:2*W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ))≤(2*W*(Cb^(3/2:ℝ)+8))*K^(D*(3/2)):=by
    rw[Real.mul_rpow hCb.le (Real.rpow_nonneg hK0.le _),←Real.rpow_mul hK0.le]
    rw[show 2*W*(Cb^(3/2:ℝ)+8)*K^(D*(3/2))=2*W*(Cb^(3/2:ℝ)*K^(D*(3/2))+8*K^(D*(3/2))) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hLow (by norm_num)) _) (by positivity)
  have H:=Real.rpow_le_rpow (by positivity:0≤2*W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ))) hInner (by norm_num:0≤(1/3:ℝ))
  rw[Real.mul_rpow (by positivity:0≤2*W*(Cb^(3/2:ℝ)+8)) (Real.rpow_nonneg hK0.le _),
    ←Real.rpow_mul hK0.le,show D*(3/2)*(1/3)=D/2 by ring] at H
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hPi) hB).trans_eq (by ring)

/-- Actual m^4 choice, uniform error and broad-family energy factor. -/
theorem annular_mass_parameter (m C:ℝ)(hm:1≤m)(hC:0≤C):
    4+C/m^4*m^2≤4+C∧1+C/m^4*m^2≤1+C:=by
  have hm0:0<m:=by linarith
  have H:C/m^4*m^2≤C:=by
    rw[div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos hm0 4)).mpr
    have H:m^2≤m^4:=by
      have H2:1≤m^2:=by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr H2) (sq_nonneg m)]
    exact mul_le_mul_of_nonneg_left H hC
  constructor <;> linarith

theorem annular_mass_residual (m ζ:ℝ)(hm:1≤m)(hζ:0≤ζ):
    1+(m^4)^(100*ζ)≤2*m^(400*ζ):=by
  rw[←Real.rpow_natCast_mul (by linarith:0≤m)]
  norm_num only [Nat.cast_ofNat]
  rw[show (4:ℝ)*(100*ζ)=400*ζ by ring]
  have H:1≤m^(400*ζ):=Real.one_le_rpow hm (by positivity)
  linarith
end
end R532
