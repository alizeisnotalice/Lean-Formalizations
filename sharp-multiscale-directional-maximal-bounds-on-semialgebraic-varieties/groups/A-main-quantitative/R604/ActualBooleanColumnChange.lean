module
public import R604.ActualUniformBooleanCut

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section

/-- A finite cut can be incident to at most two consecutive intervals
of any strictly increasing column sequence. An arbitrary number of
observed columns cannot increase this exact change-count bound. -/
theorem actual_column_cut_change_count {L:ℕ}(y:ℕ→ℝ)(hy:∀j< L,y j<y (j+1))
    (S:Finset ℝ)(J:Finset ℕ)(hJ:∀j∈J,j<L)
    (hHit:∀j∈J,∃c∈S,c∈Icc (y j) (y (j+1))):
    J.card≤2*S.card:=by
  have hmono:∀j k,j<k→k≤L→y j<y k:=by
    intro j k hjk hk
    induction k with
    | zero=>omega
    | succ k ih=>
      by_cases h:j=k
      · subst j;exact hy k (by omega)
      · exact (ih (by omega) (by omega)).trans (hy k (by omega))
  choose cut hc hcut using hHit
  let F:J→ℝ×Bool:=fun j=>(cut j.val j.property,decide (cut j.val j.property=y j.val))
  have hFin:∀j:J,F j∈S.product (Finset.univ:Finset Bool):=fun j=>Finset.mem_product.mpr ⟨hc j.val j.property,Finset.mem_univ _⟩
  have hImpossible:∀j k:J,j.val<k.val→F j=F k→False:=by
    intro j k hjk h
    have hEq:cut j.val j.property=cut k.val k.property:=congrArg Prod.fst h
    have hTag:(cut j.val j.property=y j.val)↔(cut k.val k.property=y k.val):=by
      have H:=congrArg Prod.snd h
      exact decide_eq_decide.mp H
    have hJk:j.val+1≤k.val:=by omega
    have hLe:y (j.val+1)≤y k.val:=by
      rcases eq_or_lt_of_le hJk with hh|hh
      · rw [hh]
      · exact (hmono _ _ hh (hJ k.val k.property).le).le
    have heq:cut k.val k.property=y k.val:=le_antisymm
      (hEq ▸ ((hcut j.val j.property).2.trans hLe))
      (hcut k.val k.property).1
    have heqJ:=hTag.mpr heq
    exact (hmono j.val k.val hjk (hJ k.val k.property).le).ne
      (heqJ.symm.trans (hEq.trans heq))
  have hInj:Function.Injective F:=by
    intro j k h
    apply Subtype.ext
    rcases lt_trichotomy j.val k.val with hL|hEq|hR
    · exact (hImpossible j k hL h).elim
    · exact hEq
    · exact (hImpossible k j hR h.symm).elim
  have H:=Fintype.card_le_of_injective (fun j:J=>(⟨F j,hFin j⟩:↥(S.product (Finset.univ:Finset Bool)))) (fun i j h=>hInj (congrArg Subtype.val h))
  rw [Fintype.card_coe,Fintype.card_coe] at H
  change J.card≤(S ×ˢ (Finset.univ:Finset Bool)).card at H
  rw [Finset.card_product,Finset.card_univ] at H
  simpa [mul_comm] using H

/-- Genuine parameter-polynomial Boolean predicates on arbitrary
strictly increasing columns change at most twice the number of their
actual real cuts. Therefore the proof gives uniform quadratic
complexity in the predicate degree and syntax, independently of L. -/
theorem actual_semialgebraic_column_changes {n D L:ℕ}(A:SAExpr (n+1))(hS:A.size≤D)(hD:A.degree≤D)
    (p:Ambient n)(y:ℕ→ℝ)(hy:∀j<L,y j<y (j+1)):
    ((Finset.range L).filter (fun j=>¬(A.holds (concatAmbient p (scalarPoint (y j)))↔
      A.holds (concatAmbient p (scalarPoint (y (j+1))))))).card≤2*D^2:=by
  let S:=cadUniformBooleanCut A p
  let J:Finset ℕ:=(Finset.range L).filter (fun j=>¬(A.holds (concatAmbient p (scalarPoint (y j)))↔
      A.holds (concatAmbient p (scalarPoint (y (j+1))))))
  apply (actual_column_cut_change_count y hy S J (fun j hj=>Finset.mem_range.mp (Finset.mem_filter.mp hj).1) ?_).trans
    (Nat.mul_le_mul_left _ (cadUniformBooleanCut_card A hS hD p))
  intro j hj
  by_contra! hNo
  have hL:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have h:=cadUniformBooleanCut_constancy A p (S:=Icc (y j) (y (j+1))) ordConnected_Icc
    (fun u hu h=>hNo u h hu)
    (left_mem_Icc.mpr (hy j hL).le) (right_mem_Icc.mpr (hy j hL).le)
  exact (Finset.mem_filter.mp hj).2 h

end
end R604
