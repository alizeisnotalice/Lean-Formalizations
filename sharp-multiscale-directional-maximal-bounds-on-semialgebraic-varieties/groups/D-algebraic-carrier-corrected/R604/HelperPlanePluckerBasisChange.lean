module
public import R604.HelperPlanePluckerRealPoints
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPlucker_basis_change {n d:ℕ}{P:PlaneMatrix n}(hP:IsPlaneProjection d P)
    {b c:Fin d↪Fin n}{J K:Matrix (Fin n) (Fin d) ℝ}
    (hJ:ActualPlaneGraphChart P b J)(hK:ActualPlaneGraphChart P c K):
    ∃r:ℝ,r≠0∧actualPluckerVector K=r•actualPluckerVector J:=by
  let G:=K.submatrix b id
  have hKG:K=J*G:=by
    ext i j
    let v:=actualGraphVectors K j
    have hv:v∈planeRange P:=by
      rw [←actualGraphLinear_range hP hK]
      refine ⟨WithLp.toLp 2 (Pi.single j 1),?_⟩
      ext l
      rw [actualGraphLinear_coord]
      simp [v,actualGraphVectors,Pi.single_apply]
    rw [←actualGraphLinear_range hP hJ] at hv
    obtain ⟨u,hu⟩:=hv
    have hU:=congrArg (coordinateProjection b) hu
    rw [actualGraphLinear_projection hJ] at hU
    have H:=congrArg (fun z:Ambient n=>z i) hu
    rw [actualGraphLinear_coord,hU] at H
    simpa [G,v,actualGraphVectors,coordinateProjection,Matrix.mul_apply] using H.symm
  have hPiv:(J*G).submatrix c id=(J.submatrix c id)*G:=by
    ext i j; simp [Matrix.mul_apply]
  have hG:G.det≠0:=by
    intro H
    have hEq:=hK.2.1
    rw [hKG,hPiv] at hEq
    have hDet:=congrArg Matrix.det hEq
    rw [Matrix.det_mul,H,mul_zero,Matrix.det_one] at hDet
    exact zero_ne_one hDet
  refine ⟨G.det,hG,?_⟩
  ext l
  let t:Fin d→Fin n:=(pluckerIndex n d).symm l
  have H:pluckerIndex n d t=l:=Equiv.apply_symm_apply _ _
  rw [←H,actualPluckerVector_coord]
  change actualPlucker K t=G.det*actualPluckerVector J (pluckerIndex n d t)
  rw [actualPluckerVector_coord,hKG]
  unfold actualPlucker
  have hEq:(J*G).submatrix t id=(J.submatrix t id)*G:=by
    ext i j; simp [Matrix.mul_apply]
  rw [hEq,Matrix.det_mul,mul_comm]

theorem actualPlucker_zariski_basis_invariant {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {P:PlaneMatrix n}(hP:IsPlaneProjection d P)
    {b c:Fin d↪Fin n}{J K:Matrix (Fin n) (Fin d) ℝ}
    (hJ:ActualPlaneGraphChart P b J)(hK:ActualPlaneGraphChart P c K):
    actualPluckerVector J∈actualSlopeProjectiveZariski e s↔
    actualPluckerVector K∈actualSlopeProjectiveZariski e s:=by
  obtain ⟨r,hr,hEq⟩:=actualPlucker_basis_change hP hJ hK
  have hCone:actualRealCone (actualSlopeProjectiveZariski e s):=(actualSlopeProjectiveZariski_spec e s).2.1
  constructor
  · intro H;rw [hEq];exact hCone _ H r
  · intro H
    have h:=hCone _ H r⁻¹
    rw [hEq,smul_smul,inv_mul_cancel₀ hr,one_smul] at h
    exact h

end
end R604
