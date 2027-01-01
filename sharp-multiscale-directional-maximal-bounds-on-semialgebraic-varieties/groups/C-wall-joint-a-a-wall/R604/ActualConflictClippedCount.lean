module
public import R604.ActualConflictClippedChanges

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

/-- Exact deterministic count of new adjacent strings after clipping
to one old gap, with a finite roster F of marks from the new objects
that actually conflict. Comparing with two old endpoint marks adds
at most twice the original pair-inversion budget to each existence
budget. -/
theorem actual_conflict_clipped_count {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    (U F:Finset α)(a b:α)(P:ℕ)(hF:F⊆U)
    (ha:∀j≤L,a∈A j)(hb:∀j≤L,b∈A j)
    (hU:∀j≤L,A j⊆U)(hr:∀j≤L,Set.InjOn (r j) (A j:Set α))
    (hDel:∀c∈U,((Finset.range L).filter (fun j=>c∈A j\A (j+1))).card≤P)
    (hIns:∀c∈U,((Finset.range L).filter (fun j=>c∈A (j+1)\A j)).card≤P)
    (hInv:∀p∈U.product U,((Finset.range L).filter (fun j=>p∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))).card≤P)
    (C:Finset (AdjacentSegment α))(hC:∀S∈C,IsAdjacentSegment L (fun j=>clippedMarks (A j) (r j) F a b) r S):
    C.card≤(2+F.card)+3*(2+F.card)*(3*P)+4*(2+F.card)^2*(3*P):=by
  let V:=insert a (insert b F)
  let T:=fun j=>clippedMarks (A j) (r j) F a b
  have hV:V⊆U:=by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact hU 0 (Nat.zero_le _) (ha 0 (Nat.zero_le _))
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact hU 0 (Nat.zero_le _) (hb 0 (Nat.zero_le _))
    · exact hF hc
  have hA0:a∈U:=hV (Finset.mem_insert_self _ _)
  have hB0:b∈U:=hV (by simp [V])
  have hTS:∀j≤L,T j⊆V:=by
    intro j hj c hc
    rcases Finset.mem_insert.mp hc with h|hc
    · simpa [V,h]
    rcases Finset.mem_insert.mp hc with h|hc
    · simpa [V,h]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).2)
  have hD:∀c∈V,((Finset.range L).filter (fun j=>c∈T j\T (j+1))).card≤3*P:=by
    intro c hc
    let F0:=(Finset.range L).filter (fun j=>c∈A j\A (j+1))
    let F1:=(Finset.range L).filter (fun j=>(a,c)∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))
    let F2:=(Finset.range L).filter (fun j=>(c,b)∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))
    have HS:((Finset.range L).filter (fun j=>c∈T j\T (j+1)))⊆F0∪F1∪F2:=by
      intro j hj
      obtain ⟨hJ,h⟩:=Finset.mem_filter.mp hj
      have h1: j≤L:=(Finset.mem_range.mp hJ).le
      have h2: j+1≤L:=Nat.succ_le_of_lt (Finset.mem_range.mp hJ)
      have H:=clippedMarks_deletion (Finset.mem_inter.mpr ⟨ha j h1,ha (j+1) h2⟩)
        (Finset.mem_inter.mpr ⟨hb j h1,hb (j+1) h2⟩) (hr (j+1) h2) h
      rcases H with H|H|H
      · simp [F0,F1,F2,hJ,(Finset.mem_sdiff.mp H).1,(Finset.mem_sdiff.mp H).2]
      · simp [F0,F1,F2,hJ,H]
      · simp [F0,F1,F2,hJ,H]
    have H0:F0.card≤P:=hDel c (hV hc)
    have H1:F1.card≤P:=hInv (a,c) (Finset.mem_product.mpr ⟨hA0,hV hc⟩)
    have H2:F2.card≤P:=hInv (c,b) (Finset.mem_product.mpr ⟨hV hc,hB0⟩)
    have HH:=Finset.card_le_card HS
    have HU:=Finset.card_union_le (F0∪F1) F2
    have HU':=Finset.card_union_le F0 F1
    omega
  have hI:∀c∈V,((Finset.range L).filter (fun j=>c∈T (j+1)\T j)).card≤3*P:=by
    intro c hc
    let F0:=(Finset.range L).filter (fun j=>c∈A (j+1)\A j)
    let F1:=(Finset.range L).filter (fun j=>(c,a)∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))
    let F2:=(Finset.range L).filter (fun j=>(b,c)∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))
    have HS:((Finset.range L).filter (fun j=>c∈T (j+1)\T j))⊆F0∪F1∪F2:=by
      intro j hj
      obtain ⟨hJ,h⟩:=Finset.mem_filter.mp hj
      have h1: j≤L:=(Finset.mem_range.mp hJ).le
      have h2: j+1≤L:=Nat.succ_le_of_lt (Finset.mem_range.mp hJ)
      have H:=clippedMarks_insertion (Finset.mem_inter.mpr ⟨ha j h1,ha (j+1) h2⟩)
        (Finset.mem_inter.mpr ⟨hb j h1,hb (j+1) h2⟩) (hr j h1) h
      rcases H with H|H|H
      · simp [F0,F1,F2,hJ,(Finset.mem_sdiff.mp H).1,(Finset.mem_sdiff.mp H).2]
      · simp [F0,F1,F2,hJ,H]
      · simp [F0,F1,F2,hJ,H]
    have H0:F0.card≤P:=hIns c (hV hc)
    have H1:F1.card≤P:=hInv (c,a) (Finset.mem_product.mpr ⟨hV hc,hA0⟩)
    have H2:F2.card≤P:=hInv (b,c) (Finset.mem_product.mpr ⟨hB0,hV hc⟩)
    have HH:=Finset.card_le_card HS
    have HU:=Finset.card_union_le (F0∪F1) F2
    have HU':=Finset.card_union_le F0 F1
    omega
  have hVInv:∀p∈V.product V,((Finset.range L).filter (fun j=>p∈invertedPairs (T j) (T (j+1)) (r j) (r (j+1)))).card≤3*P:=by
    intro p hp
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hp
    have H0:=hInv p (Finset.mem_product.mpr ⟨hV h1,hV h2⟩)
    apply Nat.le_trans _ (show P≤3*P by omega)
    apply (Finset.card_le_card ?_).trans H0
    intro j hj
    obtain ⟨hJ,h⟩:=Finset.mem_filter.mp hj
    have h1: j≤L:=(Finset.mem_range.mp hJ).le
    have h2: j+1≤L:=Nat.succ_le_of_lt (Finset.mem_range.mp hJ)
    exact Finset.mem_filter.mpr ⟨hJ,clippedMarks_inverted_subset (Finset.mem_inter.mpr ⟨ha j h1,ha (j+1) h2⟩)
      (Finset.mem_inter.mpr ⟨hb j h1,hb (j+1) h2⟩) h⟩
  have H:=actual_conflict_segment_count V (3*P) C hC hTS
    (fun j hj=>(hr j hj).mono (clippedMarks_subset (ha j hj) (hb j hj))) hD hI hVInv
  have hv:V.card≤2+F.card:=by
    have H0:=Finset.card_insert_le a (insert b F)
    have H1:=Finset.card_insert_le b F
    dsimp [V];omega
  exact H.trans (by gcongr)

end
end R604
