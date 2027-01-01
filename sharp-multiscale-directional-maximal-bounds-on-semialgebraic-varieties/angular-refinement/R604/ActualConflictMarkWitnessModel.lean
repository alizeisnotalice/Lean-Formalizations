module
public import R604.ActualConflictMarkMeasurable

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem FiniteMarkFamily.actual_witnesses {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {B L:ℕ}(D:FiniteMarkFamily Ω κ B)(x:β→Ω)
    (c:MarkSegmentName β L B)(hc:c∈D.segmentFamily Finset.univ (fun i=>x i)):
    ∃W:Finset β,W.card≤4∧∀H:Finset β,W⊆H→
      c∈D.segmentFamily H (fun i=>x i)∧
      D.conflictSet H (fun i=>x i) c=D.conflictSet Finset.univ (fun i=>x i) c∧
      ∀i∉H,x i∉D.conflictSet H (fun j=>x j) c:=by
  have hS:IsAdjacentSegment L (D.samplePresent Finset.univ (fun i=>x i))
    (fun j=>markRank (D.sampleKey Finset.univ (fun i=>x i) j)) (markSegmentDecode c):=(Finset.mem_filter.mp hc).2
  obtain ⟨W,_,hW,hRet⟩:=segment_four_object_witness hS markOwner (Finset.univ:Finset β) (by simp)
  refine ⟨W,hW,fun H hH=>?_⟩
  have hNew:IsAdjacentSegment L (D.samplePresent H (fun i=>x i))
    (fun j=>markRank (D.sampleKey H (fun i=>x i) j)) (markSegmentDecode c):=
      (D.segment_retained_rank H x _).mp (hRet H hH)
  have hhc:c∈D.segmentFamily H (fun i=>x i):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNew⟩
  have hEq:=D.conflictSet_retained H x c hhc
  refine ⟨hhc,hEq,?_⟩
  intro i hi
  rw [hEq]
  rintro ⟨j,hj,m,hm,h1,h2⟩
  let a:MarkName β B:=Sum.inr (i,m)
  have ha:a∈D.samplePresent Finset.univ (fun i=>x i) j:=by simp [a,FiniteMarkFamily.samplePresent,markInput,hm]
  have hK:D.sampleKey Finset.univ (fun i=>x i) j a=D.key (x i) j m:=by simp [a,FiniteMarkFamily.sampleKey,markInput]
  have l:markRank (D.sampleKey Finset.univ (fun i=>x i) j) c.2.2.1<
      markRank (D.sampleKey Finset.univ (fun i=>x i) j) a:=
    markRank_of_key_lt _ (hK.symm ▸ h1)
  have r:markRank (D.sampleKey Finset.univ (fun i=>x i) j) a<
      markRank (D.sampleKey Finset.univ (fun i=>x i) j) c.2.2.2:=
    markRank_of_key_lt _ (hK.symm ▸ h2)
  have HAdj:=hS.2.2.1 j hj
  rcases he:c.2.2 with ⟨u,v⟩
  have he':(markSegmentDecode c).edge=(u,v):=he
  rw [he'] at HAdj
  exact (adjacentPairs_mem.mp HAdj).2.2.2 a ha ⟨by simpa [he] using l,by simpa [he] using r⟩

/-- Actual measurable conflict sample model for the primitive marker
existence and ordered-key data. The four-witness property is proved,
not a supplied part of the model. -/
def FiniteMarkFamily.toConflictModel {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B L:ℕ}(D:FiniteMarkFamily Ω κ B)
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2}):
    ConflictSampleModel β Ω (MarkSegmentName β L B) where
  groups H x:=D.segmentFamily H x
  bad H x c:=D.conflictSet H x c
  groups_meas H c:=D.segmentFamily_measurable hEx hKey hLt hEq H c
  bad_meas H c:=D.conflictSet_measurable hEx hKey hLt H c
  witnesses x c hc:=D.actual_witnesses x c hc

/-- Exact finite roster of possible marks for a retained object set,
including both sentinels and all B internal indices per object. -/
def markRoster {β:Type*}[DecidableEq β](B:ℕ)(H:Finset β):Finset (MarkName β B):=
  (Finset.univ:Finset (Fin 2)).disjSum (H.product Finset.univ)

theorem markRoster_card {β:Type*}[DecidableEq β](B:ℕ)(H:Finset β):
    (markRoster B H).card=2+H.card*B:=by
  simp [markRoster,Finset.card_disjSum,Finset.card_product]

theorem FiniteMarkFamily.present_subset_roster {β Ω κ:Type*}[Fintype β][DecidableEq β]
    {B:ℕ}(D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(j:ℕ):
    D.samplePresent H x j⊆markRoster B H:=by
  intro a ha
  cases a with
  | inl a=>simp [markRoster]
  | inr p=>
    rcases p with ⟨i,m⟩
    have H':i∈H:=by simpa [FiniteMarkFamily.samplePresent] using (Finset.mem_filter.mp ha).2.1
    simp [markRoster,H']

theorem markSegmentDecode_injective {β:Type*}{L B:ℕ}:
    Function.Injective (markSegmentDecode (β:=β) (L:=L) (B:=B)):=by
  rintro ⟨l,u,e⟩ ⟨l',u',e'⟩ h
  have hl:l=l':=Fin.ext (congrArg AdjacentSegment.l h)
  have hu:u=u':=Fin.ext (congrArg AdjacentSegment.u h)
  have he:e=e':=congrArg AdjacentSegment.edge h
  simp [hl,hu,he]

theorem FiniteMarkFamily.segmentFamily_count {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {B L:ℕ}(D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(P:ℕ)
    (hDel:∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈D.samplePresent H x j\D.samplePresent H x (j+1))).card≤P)
    (hIns:∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈D.samplePresent H x (j+1)\D.samplePresent H x j)).card≤P)
    (hInv:∀p∈(markRoster B H).product (markRoster B H),((Finset.range L).filter
      (fun j=>p∈invertedPairs (D.samplePresent H x j) (D.samplePresent H x (j+1))
        (markRank (D.sampleKey H x j)) (markRank (D.sampleKey H x (j+1))))).card≤P):
    (D.segmentFamily (L:=L) H x).card≤(2+H.card*B)+3*(2+H.card*B)*P+4*(2+H.card*B)^2*P:=by
  let C:Finset (AdjacentSegment (MarkName β B)):=(D.segmentFamily (L:=L) H x).image markSegmentDecode
  have hC:C.card=(D.segmentFamily (L:=L) H x).card:=Finset.card_image_of_injective _ markSegmentDecode_injective
  have H0:∀S∈C,IsAdjacentSegment L (D.samplePresent H x) (fun j=>markRank (D.sampleKey H x j)) S:=by
    intro S hS
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hS
    exact (Finset.mem_filter.mp hc).2
  rw [←hC]
  have H1:=actual_conflict_segment_count (markRoster B H) P C H0
    (fun j _=>D.present_subset_roster H x j) (fun j _=>(markRank_injective _).injOn) hDel hIns hInv
  simpa only [markRoster_card] using H1

end
end R604
