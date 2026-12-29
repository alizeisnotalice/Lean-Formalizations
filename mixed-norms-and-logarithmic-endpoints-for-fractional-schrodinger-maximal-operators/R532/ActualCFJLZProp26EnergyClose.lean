module
public import R532.ActualCFJLZProp26Scalar

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem prop26_scalar_energy_close {K H A S U M lam a₁ D e v τ β d C C₁ L₁ L₂:ℝ}
    (hK:1 ≤ K)(hH:0<H)(hA:0<A)(hS:1 ≤ S)(hSK:S ≤ K)(hU:0<U)(hM:0<M)
    (hlam:0 ≤ lam)(ha:0 ≤ a₁)(hD:0 ≤ D)(hC:0 ≤ C)(hC₁:0<C₁)
    (hL₁:0<L₁)(hL₂:0 ≤ L₂)(hβ:0 ≤ β)(hd:d=3*β)(hAS:A ≤ 12*S)(hv:5*e+2*v ≤ 6*e)
    (hCount:U ≤ C₁*H^(-τ/2)*A^β)
    (hAmp:lam ≤ L₂*K^v*U*a₁)
    (hEnergy:M*U*a₁^2*K^(-2*e)/L₁ ≤ C*K^e*(K/S)^D*S⁻¹*
       (K^(2*e)*H^((τ/100)/2)*S^(3/2:ℝ)*U^(-1/2:ℝ))^(2/3:ℝ)*
       (K^(2*e)*H^(τ/100+(τ/100)/2)*M*S^(-d/2)*U^(-1/2:ℝ))^(1/3:ℝ)):
    lam^2*M^(2/3:ℝ) ≤
      (L₂^2*L₁*C*C₁^(1/2:ℝ)*(12:ℝ)^(β/2))*K^(D+6*e)*H^(-29*τ/120):=by
  have hK0:0<K:=by linarith
  have hS0:0<S:=by linarith
  let B₁:=K^(2*e)*H^((τ/100)/2)*S^(3/2:ℝ)*U^(-1/2:ℝ)
  let B₂:=K^(2*e)*H^(τ/100+(τ/100)/2)*M*S^(-d/2)*U^(-1/2:ℝ)
  have hIdent:=projection_energy_power_identity (e:=e) (κ:=τ/100) (ζ:=τ/100) (d:=d) hK0 hH hS0 hU hM
  change K^e*S⁻¹*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)=_ at hIdent
  change M*U*a₁^2*K^(-2*e)/L₁ ≤ C*K^e*(K/S)^D*S⁻¹*B₁^(2/3:ℝ)*B₂^(1/3:ℝ) at hEnergy
  rw [show C*K^e*(K/S)^D*S⁻¹*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)=C*(K/S)^D*(K^e*S⁻¹*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)) by ring,hIdent] at hEnergy
  have hAmp':lam^2 ≤ (L₂*K^v*U*a₁)^2:=pow_le_pow_left₀ hlam hAmp 2
  have hEn:=mul_le_mul_of_nonneg_right hEnergy (show 0 ≤ L₁*K^(2*e)*U*M^(-1/3:ℝ) by positivity)
  have hKm:K^(-2*e)*K^(2*e)=1:=by rw [←Real.rpow_add hK0,show -2*e+2*e=0 by ring,Real.rpow_zero]
  have hMm:M*M^(-1/3:ℝ)=M^(2/3:ℝ):=by
    calc
      _=M^(1:ℝ)*M^(-1/3:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hM]; congr 1;ring
  have hMU:M^(1/3:ℝ)*M^(-1/3:ℝ)=1:=by rw [←Real.rpow_add hM]; norm_num
  have hUU:U^(-1/2:ℝ)*U=U^(1/2:ℝ):=by
    calc
      _=U^(-1/2:ℝ)*U^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hU]; congr 1;ring
  have hEnL:M*U*a₁^2*K^(-2*e)/L₁*(L₁*K^(2*e)*U*M^(-1/3:ℝ))=
      U^2*a₁^2*M^(2/3:ℝ):=by
    calc
      _=U^2*a₁^2*(M*M^(-1/3:ℝ))*(K^(-2*e)*K^(2*e)):=by field_simp [hL₁.ne'] <;> ring
      _=_:=by rw [hKm,hMm,mul_one]
  have hEnR:C*(K/S)^D*(K^(3*e)*H^((τ/100)/2+(τ/100)/3)*M^(1/3:ℝ)*U^(-1/2:ℝ)*S^(-d/6))*
      (L₁*K^(2*e)*U*M^(-1/3:ℝ))=
      L₁*C*(K/S)^D*K^(5*e)*H^((τ/100)/2+(τ/100)/3)*(U^(1/2:ℝ)*S^(-d/6)):=by
    calc
      _=L₁*C*(K/S)^D*(K^(3*e)*K^(2*e))*H^((τ/100)/2+(τ/100)/3)*(U^(-1/2:ℝ)*U*S^(-d/6))*
        (M^(1/3:ℝ)*M^(-1/3:ℝ)):=by ring
      _=_:=by rw [hMU,hUU,mul_one,←Real.rpow_add hK0,show 3*e+2*e=5*e by ring]
  rw [hEnL,hEnR] at hEn
  have hOcc:=projection_energy_occupancy hH hA hS0 hU hC₁ hβ hd hAS hCount
  have hSmall:(K/S)^D ≤ K^D:=Real.rpow_le_rpow (by positivity) (div_le_self hK0.le hS) hD
  calc
    _ ≤ (L₂*K^v*U*a₁)^2*M^(2/3:ℝ):=mul_le_mul_of_nonneg_right hAmp' (Real.rpow_nonneg hM.le _)
    _=L₂^2*K^(2*v)*(U^2*a₁^2*M^(2/3:ℝ)):=by
      rw [show K^(2*v)=(K^v)^2 by rw [←Real.rpow_mul_natCast hK0.le]; congr 1;ring]
      ring
    _ ≤ L₂^2*K^(2*v)*(L₁*C*(K/S)^D*K^(5*e)*H^((τ/100)/2+(τ/100)/3)*(U^(1/2:ℝ)*S^(-d/6))):=by gcongr
    _ ≤ L₂^2*K^(2*v)*(L₁*C*K^D*K^(5*e)*H^((τ/100)/2+(τ/100)/3)*(C₁^(1/2:ℝ)*(12:ℝ)^(β/2)*H^(-τ/4))):=by gcongr
    _=(L₂^2*L₁*C*C₁^(1/2:ℝ)*(12:ℝ)^(β/2))*(K^(2*v)*K^D*K^(5*e))*(H^((τ/100)/2+(τ/100)/3)*H^(-τ/4)):=by ring
    _=(L₂^2*L₁*C*C₁^(1/2:ℝ)*(12:ℝ)^(β/2))*K^(D+(5*e+2*v))*H^(-29*τ/120):=by
      rw [←Real.rpow_add hK0,←Real.rpow_add hK0,←Real.rpow_add hH,
          show 2*v+D+5*e=D+(5*e+2*v) by ring,
          show (τ/100)/2+(τ/100)/3+(-τ/4)=-29*τ/120 by ring]
    _ ≤ _:=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) (by positivity)) (by positivity)

end R532.CFJLZSelection
