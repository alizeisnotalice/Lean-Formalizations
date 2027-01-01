module
public import R604.ActualPlaneGeometry
public import R604.ActualCompactLexChoice
public import R604.ActualMarkerGroupCarrier

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical Topology InnerProductSpace
noncomputable section

/-- Actual Stiefel frames spanning the projection's d-plane,
encoded as d column vectors. Orthonormality and the range equation
alone imply spanning, because the projection has exact rank d. -/
def actualPlaneFrameSet {n d:ℕ}(P:PlaneMatrix n):Set (Ambient (d*n)):=
  {w|Orthonormal ℝ (markerGroupDecode w:Fin d→Ambient n)∧
    ∀i:Fin d,markerGroupDecode w i∈planeRange P}

theorem actualPlaneColumnContinuous (n d:ℕ)(i:Fin d):
    Continuous (fun w:Ambient (d*n)=>markerGroupDecode w i):=by
  unfold markerGroupDecode
  apply (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).comp
  apply continuous_pi
  intro j
  exact (continuous_apply (finProdFinEquiv (i,j))).comp (PiLp.continuous_ofLp 2 _)

theorem actualPlaneFrameSet_nonempty {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P):
    (actualPlaneFrameSet (d:=d) P).Nonempty:=by
  let A:Ambient d→ₗᵢ[ℝ] Ambient n:=(planeSubspace P).subtypeₗᵢ.comp (planeFrame P hP).toLinearIsometry
  let v:Fin d→Ambient n:=A∘(fun i=>EuclideanSpace.single i (1:ℝ))
  refine ⟨markerGroupEncode v,?_⟩
  have hE:markerGroupDecode (markerGroupEncode v)=v:=funext (markerGroupDecode_encode v)
  change Orthonormal ℝ (markerGroupDecode (markerGroupEncode v))∧∀i,markerGroupDecode (markerGroupEncode v) i∈planeRange P
  rw [hE]
  refine ⟨A.orthonormal_comp_iff.mpr EuclideanSpace.orthonormal_single,?_⟩
  intro i
  rw [planeRange_eq_subspace P hP]
  exact (planeFrame P hP (EuclideanSpace.single i 1)).property

theorem actualPlaneFrameSet_closed {n d:ℕ}(P:PlaneMatrix n):
    IsClosed (actualPlaneFrameSet (d:=d) P):=by
  let A:=(⋂i:Fin d,⋂j:Fin d,
    {w:Ambient (d*n)|⟪markerGroupDecode w i,markerGroupDecode w j⟫_ℝ=(if i=j then 1 else 0)})
  let B:=(⋂i:Fin d,⋂j:Fin n,
    {w:Ambient (d*n)|∑k:Fin n,P j k*(markerGroupDecode w i) k=(markerGroupDecode w i) j})
  have hA:IsClosed A:=isClosed_iInter (fun i=>isClosed_iInter (fun j=>
    isClosed_eq ((actualPlaneColumnContinuous n d i).inner (actualPlaneColumnContinuous n d j)) continuous_const))
  have hB:IsClosed B:=by
    apply isClosed_iInter;intro i
    apply isClosed_iInter;intro j
    apply isClosed_eq _ ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp (actualPlaneColumnContinuous n d i)))
    exact continuous_finsetSum _ (fun k _=>continuous_const.mul ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (actualPlaneColumnContinuous n d i))))
  have hEq:actualPlaneFrameSet (d:=d) P=A∩B:=by
    ext w
    simp only [actualPlaneFrameSet,Set.mem_setOf_eq,orthonormal_iff_ite,A,B,Set.mem_inter_iff,Set.mem_iInter]
    rfl
  rw [hEq]
  exact hA.inter hB

theorem actualPlaneFrameSet_compact {n d:ℕ}(P:PlaneMatrix n):
    IsCompact (actualPlaneFrameSet (d:=d) P):=by
  let S:Set (Fin (d*n)→ℝ):=Set.pi Set.univ (fun _=>Icc (-1:ℝ) 1)
  have hS:IsCompact S:=isCompact_univ_pi (fun _=>isCompact_Icc)
  have hI:IsCompact ((WithLp.toLp 2) '' S):=hS.image (PiLp.continuous_toLp 2 _)
  apply hI.of_isClosed_subset (actualPlaneFrameSet_closed P)
  intro w hw
  refine ⟨w.ofLp,?_,rfl⟩
  intro i _
  have H:|w i|≤1:=by
    let j:Fin d:=(finProdFinEquiv.symm i).1
    let k:Fin n:=(finProdFinEquiv.symm i).2
    have hC:markerGroupDecode w j k=w i:=by
      simp only [markerGroupDecode,PiLp.toLp_apply,j,k]
      rw [Prod.eta,Equiv.apply_symm_apply]
    rw [←hC]
    exact (PiLp.norm_apply_le (markerGroupDecode w j) k).trans_eq (hw.1.norm_eq_one j)
  exact abs_le.mp H

theorem actual_plane_compact_frame_min {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P):
    ∃!w:Ambient (d*n),w∈actualPlaneFrameSet P∧∀u∈actualPlaneFrameSet P,¬ambientLexLess u w:=by
  obtain ⟨w,hw,hMin⟩:=actual_compact_lex_min (actualPlaneFrameSet_compact (d:=d) P)
    (actualPlaneFrameSet_nonempty P hP)
  exact ⟨w,⟨hw,hMin⟩,fun u hu=>actual_compact_lex_min_unique hu.1 hw hu.2 hMin⟩

end
end R604
