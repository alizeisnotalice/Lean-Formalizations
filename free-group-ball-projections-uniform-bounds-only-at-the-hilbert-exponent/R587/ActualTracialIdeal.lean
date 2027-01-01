module
public import R587.ActualTracialOne
public import R587.ActualTracialTriangle
public import R587.ActualTracialSpectralInvariance
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeTracialNorm_smul_real (τ:RealTracialState A)(X:A){p c:ℝ}(hp:0<p)(hc:0≤c):
    freeTracialNorm τ (c•X) p=c*freeTracialNorm τ X p:=by
  unfold freeTracialNorm
  rw [freeMoment_square_smul τ X hp hc,Real.mul_rpow (Real.rpow_nonneg hc _) (freeMoment_nonneg τ (star_mul_self_nonneg X) (by positivity))]
  rw [←Real.rpow_mul hc,show p*(1/p)=1 by field_simp,Real.rpow_one]

def tracialMulLeftCLM (a:A):A→L[ℂ]A:=
  LinearMap.mkContinuous
    {toFun:=fun x=>a*x
     map_add':=by intro x y;exact mul_add _ _ _
     map_smul':=by intro c x;exact mul_smul_comm _ _ _}
    ‖a‖ (fun x=>norm_mul_le a x)

def tracialMulRightCLM (a:A):A→L[ℂ]A:=
  LinearMap.mkContinuous
    {toFun:=fun x=>x*a
     map_add':=by intro x y;exact add_mul _ _ _
     map_smul':=by intro c x;exact smul_mul_assoc _ _ _}
    ‖a‖ (fun x=>norm_mul_le x a |>.trans_eq (mul_comm ..))

theorem actual_tracial_left_contraction (τ:ComplexTracialState A)(a x:A)(ha:‖a‖≤1){p:ℝ}(hp:1≤p):
    freeTracialNorm τ.realTrace (a*x) p≤freeTracialNorm τ.realTrace x p:=by
  let L:=tracialMulLeftCLM a
  let R:=tracialMulRightCLM a
  have hL:∀y:A,‖L y‖≤‖y‖:=fun y=>(norm_mul_le a y).trans (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg y))
  have hR:∀y:A,‖R y‖≤‖y‖:=fun y=>(norm_mul_le y a).trans (by simpa using mul_le_mul_of_nonneg_left ha (norm_nonneg y))
  have hAdj:∀X Y:A,τ.complexTrace (L X*Y)=τ.complexTrace (X*R Y):=by
    intro X Y
    change τ.complexTrace ((a*X)*Y)=τ.complexTrace (X*(Y*a))
    rw [mul_assoc,τ.tracial a (X*Y),mul_assoc]
  rcases eq_or_lt_of_le hp with h|h
  · subst p;exact actual_tracial_map_contraction_one τ τ L R hR hAdj x
  · exact actual_tracial_map_contraction τ τ L R hL hR hAdj x h

theorem actual_tracial_left_ideal (τ:ComplexTracialState A)(a x:A){p:ℝ}(hp:1≤p):
    freeTracialNorm τ.realTrace (a*x) p≤‖a‖*freeTracialNorm τ.realTrace x p:=by
  by_cases h:a=0
  · rw [h,zero_mul,freeTracialNorm_zero τ (by linarith:0<p),norm_zero,zero_mul]
  · have hA:=norm_pos_iff.mpr h
    let b: A := (‖a‖⁻¹:ℝ)•a
    have hB:‖b‖≤1:=by
      unfold b
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hA.ne']
    have he:‖a‖•b=a:=by unfold b;rw [smul_smul,mul_inv_cancel₀ hA.ne',one_smul]
    calc
      _=freeTracialNorm τ.realTrace (‖a‖•(b*x)) p:=by rw [←smul_mul_assoc,he]
      _=‖a‖*freeTracialNorm τ.realTrace (b*x) p:=freeTracialNorm_smul_real τ.realTrace _ (by linarith) (norm_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_left (actual_tracial_left_contraction τ b x hB hp) (norm_nonneg _)

theorem actual_tracial_right_ideal (τ:ComplexTracialState A)(a x:A){p:ℝ}(hp:1≤p):
    freeTracialNorm τ.realTrace (x*a) p≤‖a‖*freeTracialNorm τ.realTrace x p:=by
  rw [←freeTracialNorm_star τ (x*a) (by linarith:0<p),star_mul]
  have H:=actual_tracial_left_ideal τ (star a) (star x) hp
  rw [norm_star,freeTracialNorm_star τ x (by linarith:0<p)] at H
  exact H

end R587
