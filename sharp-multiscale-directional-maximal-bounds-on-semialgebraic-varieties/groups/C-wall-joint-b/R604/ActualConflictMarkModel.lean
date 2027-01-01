module
public import R604.ActualConflictKeyRank

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

abbrev MarkName (β:Type*) (B:ℕ):=Fin 2⊕(β×Fin B)
abbrev MarkSegmentName (β:Type*) (L B:ℕ):=Fin (L+1)×Fin (L+1)×(MarkName β B×MarkName β B)

def markSegmentDecode {β:Type*}{L B:ℕ}(c:MarkSegmentName β L B):AdjacentSegment (MarkName β B):=
  ⟨c.1.val,c.2.1.val,c.2.2⟩

/-- B possible indexed marks per physical column, with two permanent
sentinels. The key contains actual height and independent priority;
a fixed mark-label tie breaker is supplied by markOrderKey. -/
structure FiniteMarkFamily (Ω κ:Type*) (B:ℕ) where
  default:Ω
  sentinel:ℕ→Fin 2→κ
  existsAt:Ω→ℕ→Fin B→Prop
  key:Ω→ℕ→Fin B→κ

def markOwner {β:Type*}{B:ℕ}:MarkName β B→Option β
  | .inl _=>none
  | .inr p=>some p.1

def markInput {β Ω:Type*}[DecidableEq β] (d:Ω)(H:Finset β)(x:H→Ω)(i:β):Ω:=
  if h:i∈H then x ⟨i,h⟩ else d

def FiniteMarkFamily.sampleKey {β Ω κ:Type*}[DecidableEq β]{B:ℕ}(D:FiniteMarkFamily Ω κ B)
    (H:Finset β)(x:H→Ω)(j:ℕ):MarkName β B→κ
  | .inl s=>D.sentinel j s
  | .inr (i,a)=>D.key (markInput D.default H x i) j a

def FiniteMarkFamily.samplePresent {β Ω κ:Type*}[Fintype β][DecidableEq β]{B:ℕ}(D:FiniteMarkFamily Ω κ B)
    (H:Finset β)(x:H→Ω)(j:ℕ):Finset (MarkName β B):=
  Finset.univ.filter (fun a=>match a with
    | .inl _=>True
    | .inr (i,a)=>i∈H∧D.existsAt (markInput D.default H x i) j a)

theorem markInput_full {β Ω:Type*}[Fintype β][DecidableEq β](d:Ω)(x:β→Ω)(i:β):
    markInput d Finset.univ (fun j=>x j) i=x i:=by simp [markInput]

theorem FiniteMarkFamily.present_retained {β Ω κ:Type*}[Fintype β][DecidableEq β]{B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(H:Finset β)(j:ℕ):
    D.samplePresent H (fun i=>x i) j=retainedMarks markOwner H (D.samplePresent Finset.univ (fun i=>x i) j):=by
  ext a
  cases a with
  | inl s=>simp [FiniteMarkFamily.samplePresent,retainedMarks,markOwner]
  | inr p=>
    rcases p with ⟨i,m⟩
    by_cases h:i∈H <;> simp [FiniteMarkFamily.samplePresent,retainedMarks,markOwner,markInput,h]

theorem FiniteMarkFamily.key_retained {β Ω κ:Type*}[Fintype β][DecidableEq β]{B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(H:Finset β)(j:ℕ)(a:MarkName β B)
    (ha:a∈D.samplePresent H (fun i=>x i) j):
    D.sampleKey H (fun i=>x i) j a=D.sampleKey Finset.univ (fun i=>x i) j a:=by
  cases a with
  | inl s=>rfl
  | inr p=>
    rcases p with ⟨i,m⟩
    have h:i∈H:=by simpa [FiniteMarkFamily.samplePresent] using (Finset.mem_filter.mp ha).2.1
    simp [FiniteMarkFamily.sampleKey,markInput,h]

def FiniteMarkFamily.segmentFamily {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω):Finset (MarkSegmentName β L B):=
  Finset.univ.filter (fun c=>IsAdjacentSegment L (D.samplePresent H x) (fun j=>markRank (D.sampleKey H x j)) (markSegmentDecode c))

def FiniteMarkFamily.conflictSet {β Ω κ:Type*}[DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(c:MarkSegmentName β L B):Set Ω:=
  {z|∃j∈Finset.Icc c.1.val c.2.1.val,∃m:Fin B,D.existsAt z j m∧
      D.sampleKey H x j c.2.2.1<D.key z j m∧D.key z j m<D.sampleKey H x j c.2.2.2}

theorem FiniteMarkFamily.segment_retained_rank {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:β→Ω)(S:AdjacentSegment (MarkName β B)):
    IsAdjacentSegment L (fun j=>retainedMarks markOwner H (D.samplePresent Finset.univ (fun i=>x i) j))
      (fun j=>markRank (D.sampleKey Finset.univ (fun i=>x i) j)) S↔
    IsAdjacentSegment L (D.samplePresent H (fun i=>x i))
      (fun j=>markRank (D.sampleKey H (fun i=>x i) j)) S:=by
  have hE:∀j:ℕ,
    adjacentPairs (retainedMarks markOwner H (D.samplePresent Finset.univ (fun i=>x i) j))
      (markRank (D.sampleKey Finset.univ (fun i=>x i) j))=
    adjacentPairs (D.samplePresent H (fun i=>x i) j) (markRank (D.sampleKey H (fun i=>x i) j)):=by
    intro j
    rw [←D.present_retained x H j]
    exact adjacentPairs_rank_congr _ _ _ (fun a ha=>(D.key_retained x H j a ha).symm)
  unfold IsAdjacentSegment
  simp_rw [hE]

theorem FiniteMarkFamily.conflictSet_retained {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:β→Ω)(c:MarkSegmentName β L B)
    (hc:c∈D.segmentFamily H (fun i=>x i)):
    D.conflictSet H (fun i=>x i) c=D.conflictSet Finset.univ (fun i=>x i) c:=by
  have Hc: IsAdjacentSegment L (D.samplePresent H (fun i=>x i)) (fun j=>markRank (D.sampleKey H (fun i=>x i) j)) (markSegmentDecode c):=(Finset.mem_filter.mp hc).2
  have hE:∀j∈Finset.Icc c.1.val c.2.1.val,
      D.sampleKey H (fun i=>x i) j c.2.2.1=D.sampleKey Finset.univ (fun i=>x i) j c.2.2.1∧
      D.sampleKey H (fun i=>x i) j c.2.2.2=D.sampleKey Finset.univ (fun i=>x i) j c.2.2.2:=by
    intro j hj
    have hP:=Hc.2.2.1 j hj
    rcases he:c.2.2 with ⟨a,b⟩
    have he':(markSegmentDecode c).edge=(a,b):=he
    rw [he'] at hP
    exact ⟨D.key_retained x H j a (adjacentPairs_mem.mp hP).1,D.key_retained x H j b (adjacentPairs_mem.mp hP).2.1⟩
  ext z
  constructor <;> rintro ⟨j,hj,m,hm,h1,h2⟩
  · exact ⟨j,hj,m,hm,(hE j hj).1 ▸ h1,(hE j hj).2 ▸ h2⟩
  · exact ⟨j,hj,m,hm,(hE j hj).1.symm ▸ h1,(hE j hj).2.symm ▸ h2⟩

end
end R604
