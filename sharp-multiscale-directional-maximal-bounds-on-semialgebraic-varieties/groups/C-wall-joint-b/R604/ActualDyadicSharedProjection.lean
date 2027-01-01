module
public import R604.ActualPhysicalGapCanonicalName

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def physicalOldSegmentSet {n s E L r:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n s E α)
    (col:ℕ→α)(x:Fin r→Ambient n×ℝ)(c:MarkSegmentName (Fin r) L (s*(n+1)^2)):Set (Ambient n):=
  let C:=P.reindex col
  let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
  let h:=fun j a=>(ofLex (F.sampleKey Finset.univ (fun i=>x i.val) j a)).1
  actualPhysicalSegmentConflict C.D c.1.val c.2.1.val (fun j=>h j c.2.2.1) (fun j=>h j c.2.2.2)

theorem physicalOldSegmentSet_measurable {n s E L r:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n s E α)
    (col:ℕ→α)(x:Fin r→Ambient n×ℝ)(c:MarkSegmentName (Fin r) L (s*(n+1)^2)):
    MeasurableSet (physicalOldSegmentSet P col x c):=
  actualPhysicalSegmentConflict_measurable _ (P.reindex col).hac _ _ _ _

theorem physicalOldSegmentSet_probability {n s E L r:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n s E α)
    (col:ℕ→α)(x:Fin r→Ambient n×ℝ)(c:MarkSegmentName (Fin r) L (s*(n+1)^2))
    (f:AmbientL2 n)(hf:f≠0):
    let C:=P.reindex col
    let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
    actualSpectralProbability f (physicalOldSegmentSet P col x c)≤
      ((actualSpectralProbability f).prod conflictUniformPriority) (F.conflictSet Finset.univ (fun i=>x i.val) c):=by
  let C:=P.reindex col
  letI:IsProbabilityMeasure (actualSpectralProbability f):=actualSpectralProbability_isProbability f hf
  exact actualPhysicalSegmentConflict_probability C.D C.hac (actualSpectralProbability f) (actualSpectralProbability_ac f) x c

theorem actual_indexed_marker_full_subset {n s r:ℕ}{a c:ℝ}
    (D:Fin s→FiberChainData n a c)(x y:Fin r→Ambient n×ℝ):
    actualIndexedMarkerSet D x⊆actualIndexedMarkerSet D (fullMarkSample x y):=by
  intro u hu
  unfold actualIndexedMarkerSet at hu ⊢
  rcases hu with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨.inl i,hi⟩))

/-- Actual strict height projection for both adjacent sample levels
with the original label's physical marker sets, transferred to its
actual old column segment. This is a common projection, not a sum of
individual error projections. -/
theorem actual_dyadic_shared_projection {n s E L r:ℕ}{α:Type*}
    (P:SamplingPreparedCell 1 n s E α)(Q:Polynomial ℕ)(src:PreparedCanonicalMarkerSource P Q)
    (col:ℕ→α)(x y:Fin r→Ambient n×ℝ)(c:MarkSegmentName (Fin r) L (s*(n+1)^2))
    (z:α)(j:ℕ)(hy:P.y z=P.y (col j))(hj₁:c.1.val≤j)(hj₂:j≤c.2.1.val)
    (hGap:physicalLabelGap P x z c.2.2.1 c.2.2.2):
    let R₀:=fun i:Fin r=>(x i).1
    let R₁:=fun i:Fin (r+r)=>(fullMarkSample x y (finSumFinEquiv.symm i)).1
    (src.totalFamily R₀).bad z⊆physicalOldSegmentSet P col x c∧
    (src.totalFamily R₁).bad z⊆physicalOldSegmentSet P col x c:=by
  dsimp only
  let R₀:=fun i:Fin r=>(x i).1
  let R₁:=fun i:Fin (r+r)=>(fullMarkSample x y (finSumFinEquiv.symm i)).1
  let C:=P.reindex col
  let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
  let h:=fun j a=>(ofLex (F.sampleKey Finset.univ (fun i=>x i.val) j a)).1
  let l:=physicalNameHeight P x z c.2.2.1
  let u:=physicalNameHeight P x z c.2.2.2
  have hEq₀:actualIndexedMarkerSet (P.D z) x=actualSampleMarkerSet (P.D z) R₀:=
    actual_indexed_marker_set_eq _ _ (Equiv.refl _)
  have hEq₁:actualIndexedMarkerSet (P.D z) (fullMarkSample x y)=actualSampleMarkerSet (P.D z) R₁:=
    actual_indexed_marker_set_eq _ _ finSumFinEquiv.symm
  have hSub:actualSampleMarkerSet (P.D z) R₀⊆actualSampleMarkerSet (P.D z) R₁:=by
    rw [←hEq₀,←hEq₁];exact actual_indexed_marker_full_subset _ _ _
  have HGap:l<P.t z∧P.t z<u∧l∈actualSampleMarkerSet (P.D z) R₀∧u∈actualSampleMarkerSet (P.D z) R₀:=by
    refine ⟨hGap.1,hGap.2.1,hEq₀ ▸ hGap.2.2.1,hEq₀ ▸ hGap.2.2.2.1⟩
  have H:=actual_physical_gap_shared_projection_label P z (col j) hy R₀ R₁ hSub l u HGap.2.2.1 HGap.2.2.2 HGap.1 HGap.2.1
  have hL:l=h j c.2.2.1:=actual_physical_name_height_column P col x z j hy _
  have hU:u=h j c.2.2.2:=actual_physical_name_height_column P col x z j hy _
  have HSub:actualStrictGapConflict (P.D (col j)) l u⊆physicalOldSegmentSet P col x c:=by
    intro ξ hξ
    unfold physicalOldSegmentSet
    change ξ∈actualPhysicalSegmentConflict C.D c.1.val c.2.1.val (fun j=>h j c.2.2.1) (fun j=>h j c.2.2.2)
    apply mem_iUnion₂.mpr
    refine ⟨j,Finset.mem_Icc.mpr ⟨hj₁,hj₂⟩,?_⟩
    change ξ∈actualStrictGapConflict (P.D (col j)) (h j c.2.2.1) (h j c.2.2.2)
    rwa [←hL,←hU]
  rw [(canonical_total_family_budget src R₀).2 z,(canonical_total_family_budget src R₁).2 z]
  exact ⟨H.1.trans HSub,H.2.trans HSub⟩

end
end R604
