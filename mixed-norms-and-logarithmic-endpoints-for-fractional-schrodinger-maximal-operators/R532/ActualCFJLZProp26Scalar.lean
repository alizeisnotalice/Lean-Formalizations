module
public import R532.ActualCFJLZLogAbsorption
public import R532.ActualCFJLZDyadicPairPhysical

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projection_energy_power_identity {K H S U M e κ ζ d:ℝ}
    (hK:0<K)(hH:0<H)(hS:0<S)(hU:0<U)(hM:0<M):
    K^e*S⁻¹*(K^(2*e)*H^(κ/2)*S^(3/2:ℝ)*U^(-1/2:ℝ))^(2/3:ℝ)*
      (K^(2*e)*H^(ζ+κ/2)*M*S^(-d/2)*U^(-1/2:ℝ))^(1/3:ℝ)=
      K^(3*e)*H^(κ/2+ζ/3)*M^(1/3:ℝ)*U^(-1/2:ℝ)*S^(-d/6):=by
  simp only [Real.mul_rpow (show 0 ≤ K^(2*e)*H^(κ/2)*S^(3/2:ℝ) by positivity) (Real.rpow_nonneg hU.le _),
    Real.mul_rpow (show 0 ≤ K^(2*e)*H^(κ/2) by positivity) (Real.rpow_nonneg hS.le _),
    Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hH.le _),
    Real.mul_rpow (show 0 ≤ K^(2*e)*H^(ζ+κ/2)*M*S^(-d/2) by positivity) (Real.rpow_nonneg hU.le _),
    Real.mul_rpow (show 0 ≤ K^(2*e)*H^(ζ+κ/2)*M by positivity) (Real.rpow_nonneg hS.le _),
    Real.mul_rpow (show 0 ≤ K^(2*e)*H^(ζ+κ/2) by positivity) hM.le,
    ←Real.rpow_mul hK.le,←Real.rpow_mul hH.le,←Real.rpow_mul hS.le,←Real.rpow_mul hU.le]
  rw [←Real.rpow_neg_one]
  calc
    _=(K^e*K^(2*e*(2/3))*K^(2*e*(1/3)))*
      (H^(κ/2*(2/3))*H^((ζ+κ/2)*(1/3)))*M^(1/3:ℝ)*
      (U^((-1/2:ℝ)*(2/3))*U^((-1/2:ℝ)*(1/3)))*
      (S^(-1:ℝ)*S^((3/2:ℝ)*(2/3))*S^((-d/2)*(1/3))):=by ring
    _=_:=by
      rw [←Real.rpow_add hK,←Real.rpow_add hK,←Real.rpow_add hH,
      ←Real.rpow_add hU,←Real.rpow_add hS,←Real.rpow_add hS]
      rw [show e+2*e*(2/3)+2*e*(1/3)=3*e by ring,show κ/2*(2/3)+(ζ+κ/2)*(1/3)=κ/2+ζ/3 by ring,show (-1/2:ℝ)*(2/3)+(-1/2)*(1/3)=-1/2 by ring,show (-1:ℝ)+(3/2)*(2/3)+(-d/2)*(1/3)=-d/6 by ring]

theorem projection_energy_occupancy {H A S U β d τ C:ℝ}
    (hH:0<H)(hA:0<A)(hS:0<S)(hU:0<U)(hC:0<C)(hβ:0 ≤ β)
    (hd:d=3*β)(hAS:A ≤ 12*S)(hCount:U ≤ C*H^(-τ/2)*A^β):
    U^(1/2:ℝ)*S^(-d/6) ≤ C^(1/2:ℝ)*(12:ℝ)^(β/2)*H^(-τ/4):=by
  have Hcount:=Real.rpow_le_rpow hU.le hCount (by norm_num:0 ≤ (1/2:ℝ))
  rw [Real.mul_rpow (by positivity:0 ≤ C*H^(-τ/2)) (Real.rpow_nonneg hA.le _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hH.le _),←Real.rpow_mul hH.le,←Real.rpow_mul hA.le] at Hcount
  rw [show -τ/2*(1/2)=-τ/4 by ring,show β*(1/2)=β/2 by ring] at Hcount
  have hA':A^(β/2) ≤ (12:ℝ)^(β/2)*S^(β/2):=by
    rw [←Real.mul_rpow (by norm_num:0 ≤ (12:ℝ)) hS.le]
    exact Real.rpow_le_rpow hA.le hAS (by positivity)
  calc
    _ ≤ C^(1/2:ℝ)*H^(-τ/4)*A^(β/2)*S^(-d/6):=mul_le_mul_of_nonneg_right Hcount (Real.rpow_nonneg hS.le _)
    _ ≤ C^(1/2:ℝ)*H^(-τ/4)*((12:ℝ)^(β/2)*S^(β/2))*S^(-d/6):=by gcongr
    _=C^(1/2:ℝ)*(12:ℝ)^(β/2)*H^(-τ/4)*(S^(β/2)*S^(-d/6)):=by ring
    _=_:=by rw [←Real.rpow_add hS,hd,show β/2+(-(3*β)/6)=0 by ring,Real.rpow_zero,mul_one]

/-- Exact logarithmic absorption in (2.21), with all constants fixed
before the physical K,H scales. -/
theorem prop26_scalar_power_impossible (C n D e τ b₀ c₀ L:ℝ)
    (hC:0 ≤ C)(hτ:0<τ)(hb:0<b₀)(hL:0<L)
    (hGap:6*e+2*c₀<29*b₀*τ/120):
    ∀ᶠK:ℝ in atTop,∀H:ℝ, K^b₀/L ≤ H →
      C*(Real.log K)^n*K^(D+6*e)*H^(-29*τ/120)<K^(D-2*c₀):=by
  let α:ℝ:=29*τ/120
  have hα:0<α:=by unfold α;positivity
  have hE:0<b₀*α-6*e-2*c₀:=by unfold α;nlinarith only [hGap]
  have H:=eventual_log_power_lt_rpow (C*L^α) n _ hE
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with K H hK X hX
  have hK0:0<K:=by linarith
  have hX0:0<X:=(div_pos (Real.rpow_pos_of_pos hK0 _) hL).trans_le hX
  have hPow:X^(-α) ≤ K^(-b₀*α)*L^α:=by
    have hp:=div_pos (Real.rpow_pos_of_pos hK0 b₀) hL
    have hh:=Real.rpow_le_rpow hp.le hX hα.le
    have hh' := inv_le_inv₀ (Real.rpow_pos_of_pos hX0 α) (Real.rpow_pos_of_pos hp α) |>.mpr hh
    rw [←Real.rpow_neg hX0.le,←Real.rpow_neg hp.le] at hh'
    rw [Real.div_rpow (Real.rpow_nonneg hK0.le _) hL.le,←Real.rpow_mul hK0.le,Real.rpow_neg hL.le,div_inv_eq_mul] at hh'
    simpa only [mul_neg,neg_mul] using hh'
  rw [show -29*τ/120 = -α by unfold α;ring]
  calc
    _ ≤ C*(Real.log K)^n*K^(D+6*e)*(K^(-b₀*α)*L^α):=by gcongr;positivity [Real.log_nonneg hK]
    _=(C*L^α)*(Real.log K)^n*K^(D+6*e-b₀*α):=by rw [show -b₀*α=-(b₀*α) by ring,Real.rpow_sub hK0,Real.rpow_neg hK0.le];ring
    _ < K^(b₀*α-6*e-2*c₀)*K^(D+6*e-b₀*α):=mul_lt_mul_of_pos_right H (Real.rpow_pos_of_pos hK0 _)
    _=_:=by
      rw [←Real.rpow_add hK0];congr 1;ring

end R532.CFJLZSelection
