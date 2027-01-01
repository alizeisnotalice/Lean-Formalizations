module
public import R604.ActualSamplingColumnReindex

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section

/-- All original labels are retained. Only the base-column list is
deduplicated and sorted. Every label has a chosen column containing
its exact original physical fiber and sentinel values. -/
theorem actual_sorted_physical_columns {n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell 1 n s E α)(T:Finset α)(hT:T.Nonempty):
    ∃L:ℕ,∃col:ℕ→α,∃idx:α→ℕ,
      L+1≤T.card∧(∀j≤L,col j∈T)∧
      (∀j<L,P.y (col j) 0<P.y (col (j+1)) 0)∧
      ∀z∈T,idx z≤L∧P.y z=P.y (col (idx z)):=by
  let Y:=T.image (fun z=>P.y z 0)
  have hY:Y.Nonempty:=hT.image _
  let L:=Y.card-1
  have hL:L+1=Y.card:=by have H:=Finset.card_pos.mpr hY;omega
  let e:=Y.orderEmbOfFin hL.symm
  have hRep:∀i:Fin (L+1),∃z∈T,P.y z 0=e i:=by
    intro i
    have H:=Y.orderEmbOfFin_mem hL.symm i
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp H
    exact ⟨z,hz,he⟩
  choose z hz hVal using hRep
  let col:ℕ→α:=fun j=>if h:j<L+1 then z ⟨j,h⟩ else z ⟨0,Nat.succ_pos _⟩
  have hCol:∀(j:ℕ)(hj:j<L+1),P.y (col j) 0=e ⟨j,hj⟩:=by
    intro j hj
    unfold col
    rw [dif_pos hj]
    exact hVal _
  have hIdx:∀u∈T,∃j:ℕ,j≤L∧P.y u=P.y (col j):=by
    intro u hu
    have huY:P.y u 0∈Y:=Finset.mem_image_of_mem _ hu
    have hr: P.y u 0∈Set.range e:=by
      rw [Finset.range_orderEmbOfFin]
      exact huY
    obtain ⟨j,hj⟩:=hr
    refine ⟨j.val,by omega,?_⟩
    ext i
    fin_cases i
    exact hj.symm.trans (hCol j.val j.isLt).symm
  let idx:α→ℕ:=fun u=>if h:u∈T then Classical.choose (hIdx u h) else 0
  refine ⟨L,col,idx,hL.trans_le Finset.card_image_le,?_,?_,?_⟩
  · intro j hj
    unfold col
    rw [dif_pos (by omega)]
    exact hz _
  · intro j hj
    rw [hCol j (by omega),hCol (j+1) (by omega)]
    exact e.strictMono (by change j<j+1;omega)
  · intro u hu
    unfold idx
    rw [dif_pos hu]
    exact Classical.choose_spec (hIdx u hu)

end
end R604
