module
public import R604.ActualPhysicalNearestGapEndpoint
public import R604.ActualPhysicalNameHeightGraph

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact strict gap of a label relative to the actual indexed sample. -/
def physicalLabelGap {m n s E:ℕ}{α β:Type*}(P:SamplingPreparedCell m n s E α)
    (R:β→Ambient n×ℝ)(z:α)(a b:MarkName β (s*(n+1)^2)):Prop:=
  let l:=physicalNameHeight P R z a
  let u:=physicalNameHeight P R z b
  let T:=actualIndexedMarkerSet (P.D z) R
  l<P.t z∧P.t z<u∧l∈T∧u∈T∧
    (∀v∈T,v<P.t z→v≤l)∧(∀v∈T,P.t z<v→u≤v)

theorem actual_label_gap_old_new {n s E L r:ℕ}{α:Type*}
    (P:SamplingPreparedCell 1 n s E α)(col:ℕ→α)
    (x y:Fin r→Ambient n×ℝ)(z:α)(j:ℕ)(hj:j≤L)(hy:P.y z=P.y (col j))
    (hRoots₀:∀i:Fin r,actualFiberMarkers (P.D (col j)) (x i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)=u})
    (hRoots₁:∀i:Fin r,actualFiberMarkers (P.D (col j)) (y i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (y i).1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) (y i).1 (m.val+1)=u})
    (hAv₀:P.t z∉actualIndexedMarkerSet (P.D z) x)
    (hAv₁:P.t z∉actualIndexedMarkerSet (P.D z) (fullMarkSample x y)):
    let C:=P.reindex col
    let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
    ∃old:MarkSegmentName (Fin r) L (s*(n+1)^2),old∈F.segmentFamily Finset.univ (fun i=>x i.val)∧
      old.1.val≤j∧j≤old.2.1.val∧physicalLabelGap P x z old.2.2.1 old.2.2.2∧
      ∃fresh∈F.newSegmentRoster x y old,
        fresh.l≤j-old.1.val∧j-old.1.val≤fresh.u∧
        physicalLabelGap P (fullMarkSample x y) z fresh.edge.1 fresh.edge.2:=by
  dsimp only
  let C:=P.reindex col
  let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
  let h₀:=fun a=>(ofLex (F.sampleKey Finset.univ (fun i=>x i.val) j a)).1
  let h₁:=fun a=>(ofLex (F.sampleKey Finset.univ (fun i=>fullMarkSample x y i.val) j a)).1
  let A₀:=F.samplePresent Finset.univ (fun i=>x i.val) j
  let A₁:=F.samplePresent Finset.univ (fun i=>fullMarkSample x y i.val) j
  let T₀:=actualIndexedMarkerSet (P.D (col j)) x
  let T₁:=actualIndexedMarkerSet (P.D (col j)) (fullMarkSample x y)
  obtain ⟨ha,hc,hRoot⟩:=actual_sampling_same_base P hy
  have hSame₀:actualIndexedMarkerSet (P.D z) x=T₀:=actual_indexed_same_base P hy x
  have hSame₁:actualIndexedMarkerSet (P.D z) (fullMarkSample x y)=T₁:=actual_indexed_same_base P hy _
  have hT:P.t z∈Ioo (C.a j) (C.c j):=by
    change P.t z∈Ioo (P.a (col j)) (P.c (col j))
    rw [←ha,←hc]
    exact P.ht z
  have hAv₀':P.t z∉T₀:=by rwa [←hSame₀]
  have hAv₁':P.t z∉T₁:=by rwa [←hSame₁]
  have hFullRoot:∀i:Fin r⊕Fin r,actualFiberMarkers (C.D j) (fullMarkSample x y i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (C.D j) (fullMarkSample x y i).1 (m.val+1)<C.c j∧
        orderedMarkerHeight (C.D j) (fullMarkSample x y i).1 (m.val+1)=u}:=by
    intro i
    cases i with
    | inl i=>exact hRoots₀ i
    | inr i=>exact hRoots₁ i
  have hImg₀:h₀ '' (A₀:Set (MarkName (Fin r) (s*(n+1)^2)))=T₀:=
    actual_physical_sample_height_image C.a C.c C.D C.hac x j hRoots₀
  have hImg₁:h₁ '' (A₁:Set (MarkName (Fin r⊕Fin r) (s*(n+1)^2)))=T₁:=
    actual_physical_sample_height_image C.a C.c C.D C.hac (fullMarkSample x y) j hFullRoot
  obtain ⟨old,hOldSeg,hOldL,hOldU,hLt,hGt,hOldLeft,hOldRight,hMax,hMin⟩:=
    actual_physical_sample_gap_segment (L:=L) C.a C.c C.D C.hac x j hj (P.t z) hT hRoots₀ hAv₀'
  have hOld:∀p∈A₀,h₀ p≤h₀ old.2.2.1∨h₀ old.2.2.2≤h₀ p:=by
    intro p hp
    have hP:h₀ p∈T₀:=hImg₀ ▸ ⟨p,hp,rfl⟩
    have hNe:h₀ p≠P.t z:=fun he=>hAv₀' (he ▸ hP)
    rcases lt_or_gt_of_ne hNe with h|h
    · exact Or.inl (hMax _ hP h)
    · exact Or.inr (hMin _ hP h)
  have hAvoid:∀p∈A₁,h₁ p≠P.t z:=by
    intro p hp he
    have hP:h₁ p∈T₁:=hImg₁ ▸ ⟨p,hp,rfl⟩
    exact hAv₁' (he ▸ hP)
  obtain ⟨fresh,hFresh,hFreshL,hFreshU,hFreshMemL,hFreshMemR,hFreshLt,hFreshGt,hFreshMax,hFreshMin⟩:=
    actual_physical_clipped_gap_segment F x y old hOldSeg j hOldL hOldU (P.t z) hLt hGt hOld hAvoid
  have hName₀:∀p,physicalNameHeight P x z p=h₀ p:=actual_physical_name_height_column P col x z j hy
  have hName₁:∀p,physicalNameHeight P (fullMarkSample x y) z p=h₁ p:=actual_physical_name_height_column P col (fullMarkSample x y) z j hy
  refine ⟨old,hOldSeg,hOldL,hOldU,?_,fresh,hFresh,hFreshL,hFreshU,?_⟩
  · unfold physicalLabelGap
    rw [hName₀,hName₀,hSame₀]
    exact ⟨hLt,hGt,hOldLeft,hOldRight,hMax,hMin⟩
  · unfold physicalLabelGap
    rw [hName₁,hName₁,hSame₁]
    refine ⟨hFreshLt,hFreshGt,hImg₁ ▸ ⟨_,hFreshMemL,rfl⟩,hImg₁ ▸ ⟨_,hFreshMemR,rfl⟩,?_,?_⟩
    · intro u hu hLt
      rw [←hImg₁] at hu
      obtain ⟨p,hp,rfl⟩:=hu
      exact hFreshMax p hp hLt
    · intro u hu hGt
      rw [←hImg₁] at hu
      obtain ⟨p,hp,rfl⟩:=hu
      exact hFreshMin p hp hGt

end
end R604
