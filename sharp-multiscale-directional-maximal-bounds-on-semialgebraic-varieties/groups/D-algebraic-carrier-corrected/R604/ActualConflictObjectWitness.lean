module
public import R604.ActualConflictWitness

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

def retainedMarks {α β:Type*}[DecidableEq α][DecidableEq β](owner:α→Option β)(R:Finset β)(A:Finset α):Finset α:=by
  classical
  exact A.filter (fun a=>match owner a with | none=>True | some v=>v∈R)

def witnessObjects {α β:Type*}[DecidableEq α][DecidableEq β](owner:α→Option β)(W:Finset α):Finset β:=
  W.biUnion (fun a=>match owner a with | none=>∅ | some v=>{v})

theorem witnessObjects_card {α β:Type*}[DecidableEq α][DecidableEq β](owner:α→Option β)(W:Finset α):
    (witnessObjects owner W).card≤W.card:=by
  unfold witnessObjects
  refine Finset.card_biUnion_le.trans ?_
  calc
    _≤∑a∈W,1:=Finset.sum_le_sum (fun a ha=>by cases h:owner a <;> simp [h])
    _=_:=by simp

theorem witnessObjects_mem {α β:Type*}[DecidableEq α][DecidableEq β]{owner:α→Option β}{W:Finset α}{a:α}{v:β}
    (ha:a∈W)(hv:owner a=some v):v∈witnessObjects owner W:=by
  apply Finset.mem_biUnion.mpr
  exact ⟨a,ha,by simp [hv]⟩

/-- Literal retention under subsampling of whole sampled objects,
with permanent sentinels (owner none), exact endpoints and
maximal string; each segment has at most four object witnesses. -/
theorem segment_four_object_witness {α β:Type*}[DecidableEq α][DecidableEq β]
    {L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}{S:AdjacentSegment α}
    (hS:IsAdjacentSegment L A r S)(owner:α→Option β)(R:Finset β)
    (hOwner:∀j≤L,∀a∈A j,∀v,owner a=some v→v∈R):
    ∃W⊆R,W.card≤4∧∀R₀:Finset β,W⊆R₀→
      IsAdjacentSegment L (fun j=>retainedMarks owner R₀ (A j)) r S:=by
  classical
  obtain ⟨U,hU,hOccurs,hRet⟩:=segment_four_mark_witness hS
  let W:=witnessObjects owner U
  have hWR:W⊆R:=by
    intro v hv
    obtain ⟨a,ha,hav⟩:=Finset.mem_biUnion.mp hv
    cases h:owner a with
    | none=>simp [h] at hav
    | some v' =>
      have hv':v=v':=by simpa [h] using hav
      obtain ⟨j,hj,haj⟩:=hOccurs a ha
      rw [hv']
      exact hOwner j hj a haj v' h
  refine ⟨W,hWR,(witnessObjects_card owner U).trans hU,fun R₀ hSub=>?_⟩
  apply hRet (fun j=>retainedMarks owner R₀ (A j)) (fun j _=>by unfold retainedMarks;exact Finset.filter_subset _ _)
  intro j hj a ha haj
  unfold retainedMarks
  apply Finset.mem_filter.mpr
  refine ⟨haj,?_⟩
  cases h:owner a with
  | none=>simp [h]
  | some v=>
    simp only [h]
    exact hSub (witnessObjects_mem ha h)

end
end R604
