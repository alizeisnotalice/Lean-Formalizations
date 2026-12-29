module
public import R532.OS29.BranchLocalDictionary

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Finite list of actual consecutive scale lengths, from fine to
coarse. Every distinguished interval occurs verbatim; zero gaps
are allowed and contribute no exponent. -/
structure BranchSchedule {ι:Type*}(a b:ι→ℕ)(S:Finset ι)(N:ℕ) where
  L : List ℕ
  index : ι→ℕ
  total : L.sum=N
  length : L.length≤2*S.card+1
  index_lt : ∀i∈S,index i<L.length
  injective : Set.InjOn index (↑S:Set ι)
  width : ∀i∈S,L.getD (index i) 0=b i-a i
  suffix : ∀i∈S,(L.take (index i)).sum=N-b i

theorem actual_branch_schedule {ι:Type*}[DecidableEq ι](a b:ι→ℕ)(S:Finset ι)(N:ℕ)
    (h:∀i∈S,a i<b i∧b i≤N)
    (hDisj:∀i∈S,∀j∈S,i≠j→b i≤a j∨b j≤a i):
    Nonempty (BranchSchedule a b S N):=by
  induction S using Finset.strongInductionOn generalizing N with
  | _ S ih=>
    by_cases hS:S.Nonempty
    · obtain ⟨i,hi,hmax⟩:=S.exists_max_image b hS
      have hB:∀j∈S.erase i,a j<b j∧b j≤a i:=by
        intro j hj
        have hjS:=Finset.mem_of_mem_erase hj
        have hjne:=Finset.ne_of_mem_erase hj
        refine ⟨(h j hjS).1,?_⟩
        rcases hDisj j hjS i hi hjne with h'|h'
        · exact h'
        · exact False.elim (not_lt_of_ge ((h' : b i≤a j).trans' (hmax j hjS)) (h j hjS).1)
      obtain ⟨D⟩:=ih (S.erase i) (Finset.erase_ssubset hi) (a i) hB
        (fun j hj k hk hjk=>hDisj j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk)
      let L:List ℕ:=(N-b i)::(b i-a i)::D.L
      let idx:=fun j:ι=>if j=i then 1 else D.index j+2
      have hSum:L.sum=N:=by
        simp only [L,List.sum_cons,D.total]
        have hiB:=(h i hi).1; have hiN:=(h i hi).2
        omega
      have hLen:L.length≤2*S.card+1:=by
        have hC:=Finset.card_erase_of_mem hi
        have hD:=D.length
        have hSpos:=hS.card_pos
        simp only [L,List.length_cons]
        omega
      have hIdx:∀j∈S,idx j<L.length:=by
        intro j hj
        by_cases he:j=i
        · simp [idx,he,L]
        · have hh:=D.index_lt j (Finset.mem_erase.mpr ⟨he,hj⟩)
          simp only [idx,if_neg he,L,List.length_cons]
          omega
      have hInj:Set.InjOn idx (↑S:Set ι):=by
        intro j hj k hk he
        by_cases hj':j=i
        · subst j
          by_contra hki
          have hki':k≠i:=fun h=>hki h.symm
          simp [idx,hki'] at he
        · by_cases hk':k=i
          · subst k; simp [idx,hj'] at he
          · simp only [idx,if_neg hj',if_neg hk',Nat.add_right_cancel_iff] at he
            exact D.injective (Finset.mem_erase.mpr ⟨hj',hj⟩) (Finset.mem_erase.mpr ⟨hk',hk⟩) he
      have hWidth:∀j∈S,L.getD (idx j) 0=b j-a j:=by
        intro j hj; by_cases he:j=i
        · subst j; simp [L,idx,List.getD_cons_succ]
        · rw [show idx j=D.index j+2 by simp [idx,he],show D.index j+2=(D.index j+1)+1 by omega]
          simp only [L,List.getD_cons_succ]
          exact D.width j (Finset.mem_erase.mpr ⟨he,hj⟩)
      have hSuf:∀j∈S,(L.take (idx j)).sum=N-b j:=by
        intro j hj
        by_cases he:j=i
        · subst j; simp [L,idx]
        · rw [show idx j=D.index j+2 by simp [idx,he],show D.index j+2=(D.index j+1)+1 by omega]
          simp only [L,List.take_succ_cons,List.sum_cons,D.suffix j (Finset.mem_erase.mpr ⟨he,hj⟩)]
          have hh: b j≤a i:=(hB j (Finset.mem_erase.mpr ⟨he,hj⟩)).2
          have hiB:=(h i hi).1; have hiN:=(h i hi).2
          omega
      exact ⟨⟨L,idx,hSum,hLen,hIdx,hInj,hWidth,hSuf⟩⟩
    · have he:=Finset.not_nonempty_iff_eq_empty.mp hS
      refine ⟨⟨[N],fun _=>0,by simp,by simp [he],?_,?_,?_,?_⟩⟩ <;> simp [he,Set.InjOn]

theorem branch_schedule_of_rounded {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m):
    Nonempty (BranchSchedule R.a R.b Finset.univ m):=
  actual_branch_schedule _ _ _ _ (fun i _=>R.bounds i) (fun i _ j _=>R.disjoint i j)

theorem list_weight_sum (w:ℕ)(L:List ℕ): (L.map (w*·)).sum=w*L.sum:=by
  induction L with
  |nil=>simp
  |cons m L ih=>simp [ih,Nat.mul_add]

theorem list_weight_take (w:ℕ)(L:List ℕ)(j:ℕ):
    ((L.map (w*·)).take j).sum=w*(L.take j).sum:=by
  rw [←List.map_take,list_weight_sum]

theorem list_weight_get (w:ℕ)(L:List ℕ)(j:ℕ):
    (L.map (w*·)).getD j 0=w*(L.getD j 0):=by
  induction L generalizing j with
  |nil=>simp
  |cons a L ih=>cases j with
    |zero=>rfl
    |succ j=>simpa [List.getD_cons_succ] using ih j

end
end R532.OS29
