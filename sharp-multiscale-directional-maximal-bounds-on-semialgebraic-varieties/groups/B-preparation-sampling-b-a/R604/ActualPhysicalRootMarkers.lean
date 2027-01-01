module
public import R604.ActualOrderedMarkerCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

/-- Actual measurable ordered roots for every fixed column fiber,
with literal dimension-only finite bound and permanent sentinels. -/
def actualPhysicalRootMarks {n s:ℕ}(a c:ℕ→ℝ)
    (D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j):
    BorelHeightMarkFamily (Ambient n) (s*(n+1)^2) where
  default:=0
  sentinel j m:=if m.val=0 then a j else c j
  existsAt ξ j m:=orderedMarkerHeight (D j) ξ (m.val+1)<c j
  height ξ j m:=orderedMarkerHeight (D j) ξ (m.val+1)
  exists_measurable j m:=
    (measurableSet_lt (orderedMarkerHeight_measurable (D j) (hac j) (m.val+1)) measurable_const).mem
  height_measurable j m:=orderedMarkerHeight_measurable (D j) (hac j) (m.val+1)

theorem actualPhysicalRootMarks_exact_ae {n s:ℕ}(a c:ℕ→ℝ)
    (D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j)
    (μ:Measure (Ambient n))(hAC:μ≪volume):
    let R:=actualPhysicalRootMarks a c D hac
    ∀ᵐξ∂μ,∀j:ℕ,actualFiberMarkers (D j) ξ=
      {u|∃m:Fin (s*(n+1)^2),R.existsAt ξ j m∧R.height ξ j m=u}:=by
  apply ae_all_iff.mpr
  intro j
  exact hAC.ae_le (orderedMarkerHeight_roster_ae (D j) (hac j))

def actualPhysicalSegmentConflict {n s:ℕ}{a c:ℕ→ℝ}
    (D:∀j,Fin s→FiberChainData n (a j) (c j))
    (l u:ℕ)(left right:ℕ→ℝ):Set (Ambient n):=
  ⋃j∈Finset.Icc l u,actualStrictGapConflict (D j) (left j) (right j)

theorem actualPhysicalSegmentConflict_measurable {n s:ℕ}{a c:ℕ→ℝ}
    (D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j)
    (l u:ℕ)(left right:ℕ→ℝ):
    MeasurableSet (actualPhysicalSegmentConflict D l u left right):=
  MeasurableSet.iUnion (fun j:ℕ=>MeasurableSet.iUnion (fun _=>actualStrictGapConflict_measurable (D j) (hac j) (left j) (right j)))

/-- Literal strict-height conflict is no larger than the full
priority conflict: all genuine marked roots are in the actual
Borel ordered roster outside a null spectral set, and strict
height insertion is independent of priority. -/
theorem actualPhysicalSegmentConflict_probability {n s:ℕ}{a c:ℕ→ℝ}
    (D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j)
    (μ:Measure (Ambient n))[IsProbabilityMeasure μ](hAC:μ≪volume)
    {r L:ℕ}(x:Fin r→Ambient n×ℝ)(C:MarkSegmentName (Fin r) L (s*(n+1)^2)):
    let R:=(actualPhysicalRootMarks a c D hac).priorityFamily
    let h:=R.sampleKey (Finset.univ:Finset (Fin r)) (fun i=>x i.val)
    μ (actualPhysicalSegmentConflict D C.1.val C.2.1.val
      (fun j=>(ofLex (h j C.2.2.1)).1) (fun j=>(ofLex (h j C.2.2.2)).1))≤
      (μ.prod conflictUniformPriority) (R.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) C):=by
  dsimp only
  let R:=(actualPhysicalRootMarks a c D hac).priorityFamily
  let h:=R.sampleKey (Finset.univ:Finset (Fin r)) (fun i=>x i.val)
  let S:=actualPhysicalSegmentConflict D C.1.val C.2.1.val (fun j=>(ofLex (h j C.2.2.1)).1) (fun j=>(ofLex (h j C.2.2.2)).1)
  let ρ:=μ.prod conflictUniformPriority
  let T:=R.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) C
  change μ S≤ρ T
  have hAE:∀ᵐz:Ambient n×ℝ∂ρ,∀j:ℕ,actualFiberMarkers (D j) z.1=
      {u|∃m:Fin (s*(n+1)^2),(actualPhysicalRootMarks a c D hac).existsAt z.1 j m∧
        (actualPhysicalRootMarks a c D hac).height z.1 j m=u}:=
    measurePreserving_fst.quasiMeasurePreserving.ae (actualPhysicalRootMarks_exact_ae a c D hac μ hAC)
  have H:∀ᵐz:Ambient n×ℝ∂ρ,z.1∈S→z∈T:=by
    filter_upwards [hAE] with z hZ hz
    obtain ⟨j,hj,hjZ⟩:=mem_iUnion₂.mp hz
    obtain ⟨u,hu,hLU⟩:=hjZ
    rw [hZ j] at hu
    obtain ⟨m,hm,he⟩:=hu
    refine ⟨j,hj,m,hm,?_ ,?_⟩
    · apply Prod.Lex.toLex_lt_toLex.mpr
      apply Or.inl
      change (ofLex (h j C.2.2.1)).1<(actualPhysicalRootMarks a c D hac).height z.1 j m
      rw [he]
      exact hLU.1
    · apply Prod.Lex.toLex_lt_toLex.mpr
      apply Or.inl
      change (actualPhysicalRootMarks a c D hac).height z.1 j m<(ofLex (h j C.2.2.2)).1
      rw [he]
      exact hLU.2
  have hS:MeasurableSet S:=actualPhysicalSegmentConflict_measurable D hac _ _ _ _
  have hEq:(ρ (Prod.fst ⁻¹' S))=μ S:=by
    have hE:Prod.fst ⁻¹' S=S×ˢ(Set.univ:Set ℝ):=by ext p;simp
    rw [hE]
    change (μ.prod conflictUniformPriority) (S×ˢ(Set.univ:Set ℝ))=_
    rw [Measure.prod_prod,measure_univ,mul_one]
  rw [←hEq]
  exact measure_mono_ae H

end
end R604
