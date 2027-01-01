module
public import R604.ActualAdjacentSegmentCoverage
public import R604.ActualPhysicalConflictMoment

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2500000

theorem priority_mark_rank_height_mono {α:Type*}[Fintype α][DecidableEq α]
    (k:α→ConflictPriorityKey) {a b:α}(h:markRank k a≤markRank k b):
    (ofLex (k a)).1≤(ofLex (k b)).1:=by
  rcases eq_or_lt_of_le h with he|he
  · have hh:=markRank_injective k he
    rw [hh]
  · have hk:=markRank_key_le k he
    rcases eq_or_lt_of_le hk with hEq|hLt
    · rw [hEq]
    · have H:=Prod.Lex.toLex_lt_toLex.mp hLt
      rcases H with H|H
      · exact H.le
      · exact H.1.le

/-- Literal sample marker set independent of a chosen finite indexing
equivalence. It is the original two sentinels and actual roots. -/
def actualIndexedMarkerSet {n s:ℕ}{β:Type*}{a c:ℝ}(D:Fin s→FiberChainData n a c)
    (R:β→Ambient n×ℝ):Set ℝ:=
  insert a (insert c (⋃i:β,actualFiberMarkers D (R i).1))

theorem actual_indexed_marker_set_eq {n s:ℕ}{β:Type*}{a c:ℝ}(D:Fin s→FiberChainData n a c)
    (R:β→Ambient n×ℝ){r:ℕ}(e:Fin r≃β):
    actualIndexedMarkerSet D R=actualSampleMarkerSet D (fun i=>(R (e i)).1):=by
  unfold actualIndexedMarkerSet actualSampleMarkerSet
  congr 2
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by simpa using hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩

theorem actual_physical_sample_height_image {n s:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (a c:ℕ→ℝ)(D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j)
    (R:β→Ambient n×ℝ)(j:ℕ)
    (hRoots:∀i:β,actualFiberMarkers (D j) (R i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (D j) (R i).1 (m.val+1)<c j∧
        orderedMarkerHeight (D j) (R i).1 (m.val+1)=u}):
    let F:=(actualPhysicalRootMarks a c D hac).priorityFamily
    (fun x=>(ofLex (F.sampleKey Finset.univ (fun i=>R i.val) j x)).1) '' (F.samplePresent Finset.univ (fun i=>R i.val) j:Set (MarkName β (s*(n+1)^2)))=
      actualIndexedMarkerSet (D j) R:=by
  dsimp only
  ext u
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases p with i|p
    · by_cases hi:i=0
      · simp [actualIndexedMarkerSet,FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,hi]
      · simp [actualIndexedMarkerSet,FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,hi]
    · have hp':orderedMarkerHeight (D j) (R p.1).1 (p.2.val+1)<c j:=by
        simpa [FiniteMarkFamily.samplePresent,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,markInput_full] using hp
      have hRoot:orderedMarkerHeight (D j) (R p.1).1 (p.2.val+1)∈actualFiberMarkers (D j) (R p.1).1:=by
        rw [hRoots p.1]
        exact ⟨p.2,hp',rfl⟩
      unfold actualIndexedMarkerSet
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_iUnion.mpr
      exact ⟨p.1,by simpa [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,markInput_full] using hRoot⟩
  · intro hu
    unfold actualIndexedMarkerSet at hu
    rcases hu with rfl|rfl|hu
    · exact ⟨.inl 0,by simp [FiniteMarkFamily.samplePresent],by simp [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks]⟩
    · exact ⟨.inl 1,by simp [FiniteMarkFamily.samplePresent],by simp [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks]⟩
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hu
      rw [hRoots i] at hi
      obtain ⟨m,hm,he⟩:=hi
      refine ⟨.inr (i,m),?_,?_⟩
      · simpa [FiniteMarkFamily.samplePresent,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,markInput_full] using hm
      · simpa [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,markInput_full] using he

/-- Each original label lies between two adjacent present marks and in a
true maximal column segment. Equal heights elsewhere are kept, and no
arbitrary single-column replacement is used. -/
theorem actual_physical_sample_gap_segment {n s L:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (a c:ℕ→ℝ)(D:∀j,Fin s→FiberChainData n (a j) (c j))(hac:∀j,a j<c j)
    (R:β→Ambient n×ℝ)(j:ℕ)(hj:j≤L)(t:ℝ)(ht:t∈Ioo (a j) (c j))
    (hRoots:∀i:β,actualFiberMarkers (D j) (R i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (D j) (R i).1 (m.val+1)<c j∧
        orderedMarkerHeight (D j) (R i).1 (m.val+1)=u})
    (hAvoid:t∉actualIndexedMarkerSet (D j) R):
    let F:=(actualPhysicalRootMarks a c D hac).priorityFamily
    let h:=fun k x=>(ofLex (F.sampleKey Finset.univ (fun i=>R i.val) k x)).1
    ∃S:MarkSegmentName β L (s*(n+1)^2),S∈F.segmentFamily Finset.univ (fun i=>R i.val)∧
      S.1.val≤j∧j≤S.2.1.val∧h j S.2.2.1<t∧t<h j S.2.2.2∧
      h j S.2.2.1∈actualIndexedMarkerSet (D j) R∧h j S.2.2.2∈actualIndexedMarkerSet (D j) R∧
      (∀u∈actualIndexedMarkerSet (D j) R,u<t→u≤h j S.2.2.1)∧
      (∀u∈actualIndexedMarkerSet (D j) R,t<u→h j S.2.2.2≤u):=by
  dsimp only
  let F:=(actualPhysicalRootMarks a c D hac).priorityFamily
  let h:=fun k x=>(ofLex (F.sampleKey Finset.univ (fun i=>R i.val) k x)).1
  let A:=F.samplePresent Finset.univ (fun i=>R i.val)
  let r:=fun k=>markRank (F.sampleKey Finset.univ (fun i=>R i.val) k)
  have hImg:(h j) '' (A j:Set (MarkName β (s*(n+1)^2)))=actualIndexedMarkerSet (D j) R:=
    actual_physical_sample_height_image a c D hac R j hRoots
  have hL:∃u∈A j,h j u<t:=by
    have hA:a j∈actualIndexedMarkerSet (D j) R:=mem_insert_self _ _
    rw [←hImg] at hA
    obtain ⟨u,hu,he⟩:=hA
    exact ⟨u,hu,he ▸ ht.1⟩
  have hU:∃u∈A j,t<h j u:=by
    have hA:c j∈actualIndexedMarkerSet (D j) R:=mem_insert_of_mem _ (mem_insert_self _ _)
    rw [←hImg] at hA
    obtain ⟨u,hu,he⟩:=hA
    exact ⟨u,hu,he ▸ ht.2⟩
  have hAv:∀u∈A j,h j u≠t:=by
    intro u hu he
    exact hAvoid (hImg ▸ ⟨u,hu,he⟩)
  obtain ⟨u,v,hEdge,hLt,hGt,hMax,hMin⟩:=actual_adjacent_gap_height (A j) (r j) (h j) t
    (fun a ha b hb hh=>priority_mark_rank_height_mono _ hh) hL hU hAv
  obtain ⟨C,hC,hCE,hCJ,hJC⟩:=actual_adjacent_segment_cover A r (u,v) hj hEdge
  let S:MarkSegmentName β L (s*(n+1)^2):= (⟨C.l,by have H:=hC.1.trans hC.2.1;omega⟩,⟨C.u,by have H:=hC.2.1;omega⟩,(u,v))
  have hS:S∈F.segmentFamily Finset.univ (fun i=>R i.val):=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have H:markSegmentDecode S=C:=by cases C; simp_all [S,markSegmentDecode]
    rw [H];exact hC
  have hu: u∈A j:=(adjacentPairs_mem.mp hEdge).1
  have hv: v∈A j:=(adjacentPairs_mem.mp hEdge).2.1
  refine ⟨S,hS,hCJ,hJC,hLt,hGt,hImg ▸ ⟨u,hu,rfl⟩,hImg ▸ ⟨v,hv,rfl⟩,?_,?_⟩
  · intro w hw hT
    rw [←hImg] at hw
    obtain ⟨i,hi,rfl⟩:=hw
    exact hMax i hi hT
  · intro w hw hT
    rw [←hImg] at hw
    obtain ⟨i,hi,rfl⟩:=hw
    exact hMin i hi hT

end
end R604
