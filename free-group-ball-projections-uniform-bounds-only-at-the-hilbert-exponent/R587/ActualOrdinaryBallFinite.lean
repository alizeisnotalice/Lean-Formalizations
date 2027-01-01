module
public import R587.ActualAmpBallFinite
public import R587.ActualTracialIdeal
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

theorem ordinaryGroupLp_eq_tracialNorm {Γ:Type*}[Group Γ][DecidableEq Γ]
    (X:GroupVNType Γ){p:ℝ}(hp:0<p):
    groupTracialLp p (X:GroupOp Γ)=freeTracialNorm groupVNComplexTrace.realTrace X p:=by
  let e:GroupVNType Γ→⋆ₐ[ℂ]GroupOp Γ:=(groupVN Γ).toStarSubalgebra.subtype
  have hE:Continuous e:=continuous_subtypeVal
  have H:=e.map_cfc (fun t:ℝ=>t^(p/2)) (star X*X)
      (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn hE (IsSelfAdjoint.star_mul_self X)
      (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
  rw [map_mul,map_star] at H
  unfold groupTracialLp freeTracialNorm freeMoment
  change (groupVectorTrace (cfc (fun t:ℝ=>t^(p/2)) (star (e X)*(e X)))).re^(1/p)=_
  rw [←H]
  rfl

theorem actual_unitary_tracialNorm_one {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:RealTracialState A)(u:unitary A)(p:ℝ):
    freeTracialNorm τ (u:A) p=1:=by
  unfold freeTracialNorm freeMoment
  rw [show star (u:A)*(u:A)=1 from u.property.1,cfc_apply_one]
  simp [τ.normalized]

theorem groupMode_norm_bound {Γ:Type*}[Group Γ][DecidableEq Γ]
    (X:GroupVNType Γ)(g:Γ){p:ℝ}(hp:1<p):
    freeTracialNorm groupVNComplexTrace.realTrace
      (groupVNCoeffCLM g X • (groupLeftUnitary g:GroupVNType Γ)) p≤freeTracialNorm groupVNComplexTrace.realTrace X p:=by
  let τ:=groupVNComplexTrace (Γ:=Γ)
  let U:=groupLeftUnitary g
  have hq:1<p/(p-1):=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:1/(p/(p-1))+1/p=1:=by field_simp;ring
  have H:=actual_tracial_Holder τ (U:GroupVNType Γ) X hq hp hpq
  have hU:freeTracialNorm τ.realTrace (U:GroupVNType Γ) (p/(p-1))=1:=actual_unitary_tracialNorm_one _ U _
  rw [hU,one_mul] at H
  have hcoeff:τ.complexTrace (star (U:GroupVNType Γ)*X)=groupVNCoeffCLM g X:=by
    change groupVectorTrace (star (U:GroupOp Γ)*(X:GroupOp Γ))=_
    rw [groupVectorTrace_eq_coeff]
    change ((star (leftRegular g)* (X:GroupOp Γ)) deltaIdentity) 1=_
    rw [leftRegular_star]
    change (leftRegular g⁻¹ ((X:GroupOp Γ) deltaIdentity)) 1=_
    rw [leftRegular_apply]
    simp only [inv_inv,mul_one]
    rfl
  rw [hcoeff] at H
  have HI:=actual_tracial_left_ideal τ (groupVNCoeffCLM g X • (1:GroupVNType Γ)) (U:GroupVNType Γ) (by linarith:1≤p)
  have h1:‖(1:GroupVNType Γ)‖≤1:=by
    change ‖(1:GroupOp Γ)‖≤1
    exact ContinuousLinearMap.norm_id_le
  rw [smul_mul_assoc,one_mul,norm_smul,actual_unitary_tracialNorm_one _ U _,mul_one] at HI
  apply HI.trans
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans H

theorem ballVN_modes (r N:ℕ)(X:GroupVNType (RankFree r)):
    ballVN r N X=∑g∈freeWordBall r N,groupVNCoeffCLM g X • (groupLeftUnitary g:GroupVNType (RankFree r)):=by
  apply groupVNCoeff_ext
  intro g
  rw [ballVN_coeff,map_sum]
  simp_rw [map_smul,groupVNCoeffCLM_unitary,smul_eq_mul]
  by_cases hg:FreeGroup.norm g≤N
  · rw [ite_eq_left hg,Finset.sum_eq_single_of_mem g ((mem_freeWordBall r N g).mpr hg)]
    · simp
    · intro b hb hbg;simp [Ne.symm hbg]
  · rw [ite_eq_right hg]
    symm;apply Finset.sum_eq_zero
    intro b hb
    have H:g≠b:=fun e=>hg ((mem_freeWordBall r N g).mp (e.symm ▸ hb))
    simp [H]

theorem actual_ballOrdinaryBounds_nonempty (r N:ℕ){p:ℝ}(hp:1<p):
    ((freeWordBall r N).card:ℝ)∈ballOrdinaryBounds r N p:=by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro A hA
  let X:GroupVNType (RankFree r):=⟨A,hA⟩
  change groupTracialLp p (ballVN r N X:GroupOp (RankFree r))≤_*groupTracialLp p (X:GroupOp (RankFree r))
  rw [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p),ballVN_modes]
  apply (freeTracialNorm_finsetSum_le _ _ _ hp).trans
  calc
    _≤∑g∈freeWordBall r N,freeTracialNorm groupVNComplexTrace.realTrace X p:=
      Finset.sum_le_sum (fun g _=>groupMode_norm_bound X g hp)
    _=_:=by simp

end R587
