module
public import R532.ActualAnnularParameterBounds

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section

/-- Original three strict gains, with a common explicit positive
minimum exponent. The broad, narrow and residual constants are
arbitrary nonnegative and independent of the output mass. -/
theorem annular_mass_gain_scalar (D β ζ:ℝ)(hD:0≤D)(hDsmall:D<1/24)
    (hβ:0<β)(hζ:0≤ζ)(hζsmall:ζ<1/800):
    ∃η:ℝ,0<η∧η≤1/2∧∀m≥1,∀A B C:ℝ,0≤A→0≤B→0≤C→
      A*m^(5/12+2*D)+B*m^(1/2-4*β*(1/4-ζ))+C*m^(400*ζ)≤
      (A+B+C)*m^(1/2-η):=by
  let η:=min (1/12-2*D) (min (4*β*(1/4-ζ)) (1/2-400*ζ))
  have hη:0<η:=by
    dsimp[η]
    exact lt_min (by linarith) (lt_min (mul_pos (by positivity) (by linarith)) (by linarith))
  have hη1:η≤1/2:=(min_le_left _ _).trans (by linarith)
  refine ⟨η,hη,hη1,?_⟩
  intro m hm A B C hA hB hC
  have h1:5/12+2*D≤1/2-η:=by have H:η≤1/12-2*D:=min_le_left _ _;linarith
  have h2:1/2-4*β*(1/4-ζ)≤1/2-η:=by
    have H:η≤4*β*(1/4-ζ):=(min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h3:400*ζ≤1/2-η:=by
    have H:η≤1/2-400*ζ:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  have H1:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm h1) hA
  have H2:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm h2) hB
  have H3:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm h3) hC
  exact (add_le_add (add_le_add H1 H2) H3).trans_eq (by ring)

/-- Scalar local broad contribution with the exact physical normalized
m^4 choice and arbitrary L² test norm bound. -/
theorem annular_weighted_broad_main_bound (m D Cb W B C L:ℝ)
    (hm:1≤m)(hD:0≤D)(hCb:0<Cb)(hW:0≤W)(hB:0≤B)(hC:0≤C)(hL:0≤L):
    let K:=m^4
    let A:=2*Real.pi*(2*W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
    let A0:=2*Real.pi*(2*W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*B
    9*Real.sqrt (A^2*m^(1/3:ℝ)*(4+C/K*m^2))*Real.sqrt (L*Real.sqrt m)≤
      (9*A0*Real.sqrt (4+C)*Real.sqrt L)*m^(5/12+2*D):=by
  let K:=m^4
  let A:=2*Real.pi*(2*W*((Cb*K^D)^(3/2:ℝ)+8*K^(-13:ℝ)))^(1/3:ℝ)*B
  let A0:=2*Real.pi*(2*W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*B
  have hm0:0<m:=by linarith
  have hK:1≤K:=one_le_pow₀ hm
  have hA0:0≤A0:=by dsimp[A0];positivity
  have hA:0≤A:=by dsimp[A];positivity
  have hAb:A≤A0*K^(D/2):=annular_broad_A_bound K D Cb W B hK hD hCb hW hB
  have hH:(4+C/K*m^2)≤4+C:=(annular_mass_parameter m C hm hC).1
  have hH0:0≤4+C/K*m^2:=by dsimp[K];positivity
  have hSq:Real.sqrt (A^2*m^(1/3:ℝ)*(4+C/K*m^2))≤ A0*K^(D/2)*m^(1/6:ℝ)*Real.sqrt (4+C):=by
    rw[Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hA,
      Real.sqrt_eq_rpow (m^(1/3:ℝ)),←Real.rpow_mul hm0.le,show (1/3:ℝ)*(1/2)=1/6 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hAb (Real.rpow_nonneg hm0.le _)) (Real.sqrt_le_sqrt hH)
      (Real.sqrt_nonneg _) (by positivity)
  have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num:0≤(9:ℝ))) (Real.sqrt_nonneg (L*Real.sqrt m))
  refine H.trans_eq ?_
  rw[Real.sqrt_mul hL,Real.sqrt_eq_rpow (Real.sqrt m),Real.sqrt_eq_rpow m,←Real.rpow_mul hm0.le,
    show (1/2:ℝ)*(1/2)=1/4 by norm_num]
  have hKpow:K^(D/2)=m^(2*D):=by
    dsimp[K];rw[←Real.rpow_natCast_mul hm0.le];congr 1;push_cast;ring
  rw[hKpow,show (5/12+2*D:ℝ)=2*D+1/6+1/4 by ring,
    Real.rpow_add hm0,Real.rpow_add hm0]
  ring
end
end R532
