module
public import R587.ActualFreeMomentRecurrence
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder Ring

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeResolvent_intertwine (Y:A){s:ℝ}(hs:0  ≤  s):
    Y*freeResolvent (star Y*Y) s=freeResolvent (Y*star Y) s*Y:=by
  let D:=star Y*Y
  let E:=Y*star Y
  let R:=freeResolvent D s
  let S:=freeResolvent E s
  have hD:0 ≤ D:=star_mul_self_nonneg _
  have hE:0 ≤ E:=mul_star_self_nonneg _
  have hR:=freeResolvent_mul_cancel hD hs
  have hS:=freeResolvent_mul_cancel hE hs
  have hInt:Y*(1+s•D)=(1+s•E)*Y:=by
    dsimp [D,E]
    simp only [mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  change Y*R=S*Y
  calc
    _=(S*(1+s•E))*(Y*R):=by rw [hS.1,one_mul]
    _=S*((1+s•E)*Y)*R:=by noncomm_ring
    _=S*(Y*(1+s•D))*R:=by rw [←hInt]
    _=S*Y*((1+s•D)*R):=by noncomm_ring
    _=_:=by rw [hR.2,mul_one]

theorem freeResolventDeficit_star_mul (τ:RealTracialState A)(Y:A){t:ℝ}(ht:0 < t):
    freeResolventDeficit τ (star Y*Y) t=freeResolventDeficit τ (Y*star Y) t:=by
  rw [freeResolventDeficit_value τ (star_mul_self_nonneg Y) ht,
    freeResolventDeficit_value τ (mul_star_self_nonneg Y) ht,τ.map_smul,τ.map_smul]
  congr 1
  rw [mul_assoc,freeResolvent_intertwine Y (inv_nonneg.mpr ht.le),←mul_assoc,τ.tracial,←mul_assoc]

theorem freeRawMoment_star_mul (τ:RealTracialState A)(Y:A)(a:ℝ):
    freeRawMoment τ (star Y*Y) a=freeRawMoment τ (Y*star Y) a:=by
  unfold freeRawMoment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [freeResolventDeficit_star_mul τ Y ht]

theorem freeRawMoment_true_product (τ:RealTracialState A){D:A}(hD:0 ≤ D)(V:A)(a:ℝ):
    freeRawMoment τ (star V*D*V) a=freeRawMoment τ (freeSqrt D*(V*star V)*freeSqrt D) a:=by
  let Y:=freeSqrt D*V
  have hC:star (freeSqrt D)=freeSqrt D:=(freeSqrt_nonneg hD).isSelfAdjoint
  have he₁:star Y*Y=star V*D*V:=by
    unfold Y
    rw [star_mul,hC,mul_assoc,←mul_assoc (freeSqrt D),freeSqrt_sq hD,←mul_assoc]
  have he₂:Y*star Y=freeSqrt D*(V*star V)*freeSqrt D:=by
    unfold Y
    rw [star_mul,hC]
    noncomm_ring
  rw [←he₁,←he₂,freeRawMoment_star_mul]

/-- Scalar discrete nonlinear recursion with the exact original
exponent; this takes no probabilistic moment premise. -/
theorem inverse_moment_increment {β c v x y:ℝ}(hβ:1 ≤ β)(hc:0 ≤ c)(hv:0 ≤ v)
    (hx:0 < x)(hy:0 < y)(hstep:c*v*x^(1+β) ≤ x-y):
    β*c*v ≤ y^(-β)-x^(-β):=by
  have hxy:y ≤ x:=by linarith [show 0 ≤ c*v*x^(1+β) by positivity]
  have hratio:1 ≤ x/y:=(one_le_div hy).mpr hxy
  have hBern:=one_add_mul_self_le_rpow_one_add (s:=x/y-1) (by linarith) hβ
  rw [show 1+(x/y-1)=x/y by ring] at hBern
  have hpow:x^(-β)*(x/y)^β=y^(-β):=by
    rw [Real.div_rpow hx.le hy.le,Real.rpow_neg hx.le,Real.rpow_neg hy.le]
    field_simp [(Real.rpow_pos_of_pos hx β).ne',(Real.rpow_pos_of_pos hy β).ne']
  have hbase:x^(-β)*β*(x/y-1) ≤ y^(-β)-x^(-β):=by
    have H:=mul_le_mul_of_nonneg_left hBern (Real.rpow_nonneg hx.le (-β))
    rw [hpow] at H
    nlinarith only [H]
  have hr:(x-y)/x ≤ x/y-1:=by
    rw [show x/y-1=(x-y)/y by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hxy
  calc
    _=β*(x^(-β))*((c*v*x^(1+β))/x):=by
      rw [Real.rpow_add hx,Real.rpow_one,Real.rpow_neg hx.le]
      field_simp [hx.ne',(Real.rpow_pos_of_pos hx β).ne']
      <;> ring
    _ ≤ β*(x^(-β))*((x-y)/x):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep hx.le) (by positivity)
    _ ≤ β*(x^(-β))*(x/y-1):=mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ _:=by simpa only [mul_comm β (x^(-β))] using hbase

end R587
