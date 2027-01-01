module
public import R604.PublicPaperVocabulary
public import R604.ActualPlaneArbitraryFrame
public import R604.ActualJointWallPartition
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section

theorem actual_plane_frame_adjoint_projection {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hV:∀i,v i∈planeRange P)(ξ:Ambient n):
    (formalLinear v) ((formalLinear v).adjoint ξ)=(planeSubspace P).starProjection ξ:=by
  let A:=formalLinear v
  have hI:Isometry A:=(actualPlaneFrameLinearIsometry v hv).isometry
  have hAA:A.adjoint ∘L A=1:=(ContinuousLinearMap.isometry_iff_adjoint_comp_self A).mp hI
  have hRange:=actualPlaneFrameLinear_range P hP v hv hV
  have h1:A (A.adjoint ξ)∈planeSubspace P:=by
    change A (A.adjoint ξ)∈(planeSubspace P:Set (Ambient n))
    rw [←planeRange_eq_subspace P hP,←hRange]
    exact ⟨A.adjoint ξ,rfl⟩
  have h2: ξ-A (A.adjoint ξ) ∈ (planeSubspace P)ᗮ:=by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hz':z∈Set.range A:=by rw [hRange,planeRange_eq_subspace P hP];exact hz
    obtain ⟨t,rfl⟩:=hz'
    rw [inner_sub_left,←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.adjoint_inner_left]
    have H:=congrArg (fun f:Ambient d→L[ℝ] Ambient d=>f (A.adjoint ξ)) hAA
    change A.adjoint (A (A.adjoint ξ))=A.adjoint ξ at H
    rw [H,sub_self]
  exact (Submodule.eq_starProjection_of_mem_orthogonal h1 h2).symm

-- Source declaration relocated unchanged to PublicPaperVocabulary: JointPsiRadial

theorem actual_joint_plane_frame_independent {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v w:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hw:Orthonormal ℝ w)
    (hV:∀i,v i∈planeRange P)(hW:∀i,w i∈planeRange P)(Ψ:AmbientPacket d)(hΨ:JointPsiRadial Ψ)(R:ℝ):
    ∀ξ:Ambient n,(actualJointPsiSymbol Ψ v (fun _=>R)).value ξ=(actualJointPsiSymbol Ψ w (fun _=>R)).value ξ:=by
  intro ξ
  apply hΨ
  have hArg (u:Fin d→Ambient n):actualPsiArguments u (fun _=>R) ξ=R•(formalLinear u).adjoint ξ:=by
    ext i
    rw [actualPsiArguments_coord]
    change _=R*((formalLinear u).adjoint ξ) i
    rw [formalLinear_adjoint_coord]
  rw [hArg v,hArg w,norm_smul,norm_smul]
  congr 1
  rw [←actualPlaneFrameLinear_norm v hv,←actualPlaneFrameLinear_norm w hw]
  rw [actual_plane_frame_adjoint_projection P hP v hv hV ξ,actual_plane_frame_adjoint_projection P hP w hw hW ξ]
end
end R604
