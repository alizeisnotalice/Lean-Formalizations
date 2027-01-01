module
public import R604.ActualConflictChangeCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- An actual maximal consecutive column string for an ordered
adjacent edge. The column list runs from 0 through L. -/
structure AdjacentSegment (α:Type*) where
  l:ℕ
  u:ℕ
  edge:α×α
deriving DecidableEq

def IsAdjacentSegment {α:Type*}[DecidableEq α]
    (L:ℕ)(A:ℕ→Finset α)(r:ℕ→α→ℕ)(S:AdjacentSegment α):Prop:=
  S.l≤S.u∧S.u≤L∧
  (∀j∈Finset.Icc S.l S.u,S.edge∈adjacentPairs (A j) (r j))∧
  (S.l>0→S.edge∉adjacentPairs (A (S.l-1)) (r (S.l-1)))∧
  (S.u<L→S.edge∉adjacentPairs (A (S.u+1)) (r (S.u+1)))

theorem segment_start_inj {α:Type*}[DecidableEq α] {L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    {S T:AdjacentSegment α}(hS:IsAdjacentSegment L A r S)(hT:IsAdjacentSegment L A r T)
    (hL:S.l=T.l)(he:S.edge=T.edge):S=T:=by
  have hU:S.u=T.u:=by
    rcases lt_trichotomy S.u T.u with h|h|h
    · have hj:S.u+1∈Finset.Icc T.l T.u:=Finset.mem_Icc.mpr ⟨by rw [←hL];have HH:=hS.1;omega,by omega⟩
      have H:=hT.2.2.1 (S.u+1) hj
      rw [←he] at H
      exact (hS.2.2.2.2 (h.trans_le hT.2.1) H).elim
    · exact h
    · have hj:T.u+1∈Finset.Icc S.l S.u:=Finset.mem_Icc.mpr ⟨by rw [hL];have HH:=hT.1;omega,by omega⟩
      have H:=hS.2.2.1 (T.u+1) hj
      rw [he] at H
      exact (hT.2.2.2.2 (h.trans_le hS.2.1) H).elim
  cases S
  cases T
  simp_all

def segmentStartPairs {α:Type*}[DecidableEq α](A:ℕ→Finset α)(r:ℕ→α→ℕ)(j:ℕ):Finset (α×α):=
  if j=0 then adjacentPairs (A 0) (r 0) else startedPairs (A (j-1)) (A j) (r (j-1)) (r j)

theorem segment_start_mem {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    {S:AdjacentSegment α}(h:IsAdjacentSegment L A r S):
    S.edge∈segmentStartPairs A r S.l:=by
  have H:=h.2.2.1 S.l (Finset.mem_Icc.mpr ⟨le_rfl,h.1⟩)
  unfold segmentStartPairs
  split
  · rename_i hh
    simpa [hh] using H
  · rename_i hn
    exact Finset.mem_sdiff.mpr ⟨H,h.2.2.2.1 (Nat.pos_of_ne_zero hn)⟩

/-- The genuine maximal strings inject into their started adjacency
pair; the latter are bounded by the actual insertion/deletion/
inversion counts. -/
theorem segment_count_started {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    (C:Finset (AdjacentSegment α))(hC:∀S∈C,IsAdjacentSegment L A r S):
    C.card≤∑j∈Finset.range (L+1),(segmentStartPairs A r j).card:=by
  let T:Finset ((j:ℕ)×(α×α)):=(Finset.range (L+1)).sigma (segmentStartPairs A r)
  have h:(T.card)=∑j∈Finset.range (L+1),(segmentStartPairs A r j).card:=Finset.card_sigma _ _
  rw [←h]
  apply Finset.card_le_card_of_injOn (fun S:AdjacentSegment α=>(⟨S.l,S.edge⟩:(j:ℕ)×(α×α)))
  · intro S hS
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_range.mpr (by change S.l<L+1;have H:=hC S hS;have h1:=H.1;have h2:=H.2.1;omega),segment_start_mem (hC S hS)⟩
  · intro S hS U hU hEq
    apply segment_start_inj (hC S hS) (hC U hU)
    · exact congrArg Sigma.fst hEq
    · injection hEq

theorem segment_count_changes {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    (C:Finset (AdjacentSegment α))(hC:∀S∈C,IsAdjacentSegment L A r S)
    (hr:∀j≤L,Set.InjOn (r j) (A j:Set α)):
    C.card≤(A 0).card+
      ∑j∈Finset.range L,((A j\A (j+1)).card+2*(A (j+1)\A j).card+
        4*(invertedPairs (A j) (A (j+1)) (r j) (r (j+1))).card):=by
  apply (segment_count_started C hC).trans
  rw [Finset.sum_range_succ']
  have H0:(segmentStartPairs A r 0).card≤(A 0).card:=by
    simpa [segmentStartPairs] using adjacentPairs_card_le (hr 0 (Nat.zero_le _))
  rw [add_comm]
  apply add_le_add H0
  apply Finset.sum_le_sum
  intro j hj
  have hj':j<L:=Finset.mem_range.mp hj
  simpa [segmentStartPairs] using startedPairs_card (hr j hj'.le) (hr (j+1) (Nat.succ_le_of_lt hj'))

end
end R604
