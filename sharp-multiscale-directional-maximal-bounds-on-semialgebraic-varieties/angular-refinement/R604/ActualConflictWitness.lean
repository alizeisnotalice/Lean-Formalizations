module
public import R604.ActualConflictDoubleCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem nonadjacent_one_witness {α:Type*}[DecidableEq α](A:Finset α)(r:α→ℕ)
    (p:α×α)(h:p∉adjacentPairs A r):
    ∃W:Finset α,W⊆A∧W.card≤1∧∀B:Finset α,B⊆A→W⊆B→p∉adjacentPairs B r:=by
  rcases p with ⟨a,b⟩
  by_cases hc:a∈A∧b∈A∧r a<r b
  · have H:¬∀c∈A,¬(r a<r c∧r c<r b):=fun hh=>h (adjacentPairs_mem.mpr ⟨hc.1,hc.2.1,hc.2.2,hh⟩)
    push_neg at H
    obtain ⟨c,hc',h1,h2⟩:=H
    refine ⟨{c},by simpa,by simp,?_⟩
    intro B hB hW hp
    exact (adjacentPairs_mem.mp hp).2.2.2 c (hW (by simp)) ⟨h1,h2⟩
  · refine ⟨∅,by simp,by simp,?_⟩
    intro B hB _ hp
    obtain ⟨h1,h2,h3,_⟩:=adjacentPairs_mem.mp hp
    exact hc ⟨hB h1,hB h2,h3⟩

theorem adjacent_retained {α:Type*}[DecidableEq α]{A B:Finset α}{r:α→ℕ}{p:α×α}
    (hB:B⊆A)(h:p∈adjacentPairs A r)(ha:p.1∈B)(hb:p.2∈B):p∈adjacentPairs B r:=by
  rcases p with ⟨a,b⟩
  obtain ⟨_,_,hab,H⟩:=adjacentPairs_mem.mp h
  exact adjacentPairs_mem.mpr ⟨ha,hb,hab,fun c hc=>H c (hB hc)⟩

/-- At most four mark labels witness exact persistence of the whole
maximal string under deletion (two endpoints and at most one
obstruction at each neighbor). -/
theorem segment_four_mark_witness {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    {S:AdjacentSegment α}(hS:IsAdjacentSegment L A r S):
    ∃W:Finset α,W.card≤4∧
      (∀a∈W,∃j≤L,a∈A j)∧
      ∀A':ℕ→Finset α,(∀j≤L,A' j⊆A j)→
        (∀j≤L,∀a∈W,a∈A j→a∈A' j)→IsAdjacentSegment L A' r S:=by
  classical
  have hLeft:∃W:Finset α,W.card≤1∧W⊆A (S.l-1)∧
      (S.l>0→∀B:Finset α,B⊆A (S.l-1)→W⊆B→S.edge∉adjacentPairs B (r (S.l-1))):=by
    by_cases hl:S.l>0
    · obtain ⟨W,hW,hc,H⟩:=nonadjacent_one_witness (A (S.l-1)) (r (S.l-1)) S.edge (hS.2.2.2.1 hl)
      exact ⟨W,hc,hW,fun _=>H⟩
    · exact ⟨∅,by simp,by simp,fun h=>False.elim (hl h)⟩
  have hRight:∃W:Finset α,W.card≤1∧(∀a∈W,S.u<L∧a∈A (S.u+1))∧
      (S.u<L→∀B:Finset α,B⊆A (S.u+1)→W⊆B→S.edge∉adjacentPairs B (r (S.u+1))):=by
    by_cases hu:S.u<L
    · obtain ⟨W,hW,hc,H⟩:=nonadjacent_one_witness (A (S.u+1)) (r (S.u+1)) S.edge (hS.2.2.2.2 hu)
      exact ⟨W,hc,fun a ha=>⟨hu,hW ha⟩,fun _=>H⟩
    · exact ⟨∅,by simp,by simp,fun h=>False.elim (hu h)⟩
  obtain ⟨V,hV,hVA,hVL⟩:=hLeft
  obtain ⟨U,hU,hUA,hUR⟩:=hRight
  let P:Finset α:={S.edge.1,S.edge.2}
  let W:=P∪V∪U
  have hP:P.card≤2:=by dsimp [P];exact (Finset.card_insert_le _ _).trans (by simp)
  have hW:W.card≤4:=by
    have H:=Finset.card_union_le (P∪V) U
    have H':=Finset.card_union_le P V
    dsimp [W];omega
  have hL:S.l≤L:=hS.1.trans hS.2.1
  have hA:=hS.2.2.1 S.l (Finset.mem_Icc.mpr ⟨le_rfl,hS.1⟩)
  have hEnd: S.edge.1∈A S.l∧S.edge.2∈A S.l:=by
    rcases h:S.edge with ⟨a,b⟩
    rw [h] at hA
    exact ⟨(adjacentPairs_mem.mp hA).1,(adjacentPairs_mem.mp hA).2.1⟩
  refine ⟨W,hW,?_ ,?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · rcases Finset.mem_union.mp h with h|h
      · refine ⟨S.l,hL,?_⟩
        rcases Finset.mem_insert.mp h with h|h
        · simpa [h] using hEnd.1
        · have h:=Finset.mem_singleton.mp h
          simpa [h] using hEnd.2
      · exact ⟨S.l-1,(Nat.sub_le _ _).trans hL,hVA h⟩
    · exact ⟨S.u+1,Nat.succ_le_of_lt (hUA a h).1,(hUA a h).2⟩
  · intro A' hSub hRet
    refine ⟨hS.1,hS.2.1,?_ ,?_ ,?_⟩
    · intro j hj
      have hj':j≤L:=(Finset.mem_Icc.mp hj).2.trans hS.2.1
      have hOld:=hS.2.2.1 j hj
      have he: S.edge.1∈A j∧S.edge.2∈A j:=by
        rcases h:S.edge with ⟨a,b⟩
        rw [h] at hOld
        exact ⟨(adjacentPairs_mem.mp hOld).1,(adjacentPairs_mem.mp hOld).2.1⟩
      exact adjacent_retained (hSub j hj') hOld
        (hRet j hj' _ (by simp [W,P]) he.1) (hRet j hj' _ (by simp [W,P]) he.2)
    · intro h
      have hj:S.l-1≤L:=(Nat.sub_le _ _).trans hL
      exact hVL h _ (hSub _ hj) (fun a ha=>hRet _ hj _ (by simp [W,ha]) (hVA ha))
    · intro h
      have hj:S.u+1≤L:=Nat.succ_le_of_lt h
      exact hUR h _ (hSub _ hj) (fun a ha=>hRet _ hj _ (by simp [W,ha]) (hUA a ha).2)

end
end R604
