module
public import R604.ActualConflictSegments

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem conflict_double_count {α β:Type*}[DecidableEq α][DecidableEq β]
    (J:Finset β)(U:Finset α)(F:β→Finset α)
    (hF:∀j∈J,F j⊆U)(B:ℕ)(hB:∀a∈U,(J.filter (fun j=>a∈F j)).card≤B):
    ∑j∈J,(F j).card≤U.card*B:=by
  have H:∀j∈J,(F j).card=∑a∈U,if a∈F j then 1 else 0:=by
    intro j hj
    have he:F j=U.filter (fun a=>a∈F j):=by ext a;exact ⟨fun h=>Finset.mem_filter.mpr ⟨hF j hj h,h⟩,fun h=>(Finset.mem_filter.mp h).2⟩
    rw [←Finset.sum_filter,Finset.sum_const]
    simpa using congrArg Finset.card he
  rw [Finset.sum_congr rfl H,Finset.sum_comm]
  calc
    _≤∑a∈U,B:=by
      apply Finset.sum_le_sum
      intro a ha
      rw [←Finset.sum_filter]
      simpa using hB a ha
    _=_:=by simp

/-- The literal finite arrangement segment bound, using only the
actual mark-presence and pairwise order-change count premises of
Lemma 8.1. No bound on the number of columns is needed. -/
theorem actual_conflict_segment_count {α:Type*}[DecidableEq α]{L:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    (U:Finset α)(B:ℕ)(C:Finset (AdjacentSegment α))(hC:∀S∈C,IsAdjacentSegment L A r S)
    (hU:∀j≤L,A j⊆U)(hr:∀j≤L,Set.InjOn (r j) (A j:Set α))
    (hDel:∀a∈U,((Finset.range L).filter (fun j=>a∈A j\A (j+1))).card≤B)
    (hIns:∀a∈U,((Finset.range L).filter (fun j=>a∈A (j+1)\A j)).card≤B)
    (hInv:∀p∈U.product U,((Finset.range L).filter (fun j=>p∈invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))).card≤B):
    C.card≤U.card+3*U.card*B+4*U.card^2*B:=by
  have hD:=conflict_double_count (Finset.range L) U (fun j=>A j\A (j+1))
    (fun j hj=>Finset.sdiff_subset.trans (hU j (Finset.mem_range.mp hj).le)) B hDel
  have hI:=conflict_double_count (Finset.range L) U (fun j=>A (j+1)\A j)
    (fun j hj=>Finset.sdiff_subset.trans (hU (j+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))) B hIns
  have hV:=conflict_double_count (Finset.range L) (U.product U) (fun j=>invertedPairs (A j) (A (j+1)) (r j) (r (j+1)))
    (by
      intro j hj p hp
      have H: p∈(A j∩A (j+1)).product (A j∩A (j+1)):=(Finset.mem_filter.mp hp).1
      obtain ⟨h1,h2⟩:=Finset.mem_product.mp H
      exact Finset.mem_product.mpr ⟨hU j (Finset.mem_range.mp hj).le (Finset.mem_inter.mp h1).1,
        hU j (Finset.mem_range.mp hj).le (Finset.mem_inter.mp h2).1⟩) B hInv
  change _≤(U ×ˢ U).card*B at hV
  rw [Finset.card_product,←pow_two] at hV
  have H:=segment_count_changes C hC hr
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  have H0: (A 0).card≤U.card:=Finset.card_le_card (hU 0 (Nat.zero_le _))
  simp only [Nat.mul_assoc]
  omega

end
end R604
