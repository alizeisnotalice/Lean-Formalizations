module
public import R604.ActualInverseTranslationTuple

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadMonotoneTranslationComplexity (n D:ℕ):ℕ:=
  2*(cadUniformLogFormulaBudgetPoly (n+3)).eval (cadAffineInverseGraphBudget n D)+
    cadUniformBooleanCutBudget (n+3) (cadQEBudget (n+4) (cadAffineInverseGraphBudget n D))+4

def cadMonotoneTranslationCard (n D:ℕ):ℕ:=
  1+2*(cadUniformLogCardBudgetPoly (n+3)).eval (cadAffineInverseGraphBudget n D)+
    (cadQEBudget (n+4) (cadAffineInverseGraphBudget n D))^2

/-- One joint semialgebraic relation for the constants of all strictly
monotone chart restrictions, retaining the ORIGINAL interval endpoints
l,r and the independent restriction endpoints a,c. -/
theorem actual_uniform_monotone_translation_family {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g):
    ∃B:SAExpr (n+5),B.size≤cadMonotoneTranslationComplexity n D∧B.degree≤cadMonotoneTranslationComplexity n D∧
      ∃C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y a c l r,(C y a c l r).card≤cadMonotoneTranslationCard n D∧∀z,B.holds (cadTuplePoint y ![a,c,l,r,z])↔z∈C y a c l r)∧
        ∀y∈V,∀a c l r,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,HasDerivAt (g y) (deriv (g y) t) t)→(∀t∈Ioo a c,deriv (g y) t≠0)→
          (StrictMonoOn (g y) (Ioo a c)∨StrictAntiOn (g y) (Ioo a c))→
          ∀t∈Ioo a c,∃q∈C y a c l r,|g y t-q| ≤scalarLogderConstant (cadAffineInverseGraphBudget n D+1)*markerDistance l r t * |deriv (g y) t|:=by
  let E:=cadAffineInverseGraphBudget n D
  let M:=cadQEBudget (n+4) E
  have hPlus:=actual_affine_inverse_graph_semialgebraic A hS hD ha 1 (by norm_num)
  have hMinus:=actual_affine_inverse_graph_semialgebraic A hS hD ha (-1) (by norm_num)
  obtain ⟨BP,hBPS,hBPD,TP,hTP,hP⟩:=actual_lemma_5_1_uniform_full hPlus
  obtain ⟨BM,hBMS,hBMD,TM,hTM,hM⟩:=actual_lemma_5_1_uniform_full hMinus
  let R:=cadAffineInverseRangeFormula A hS hD 1
  have hR:=cadAffineInverseRangeFormula_bound A hS hD 1
  let F:=cadUniformBooleanCutFormula R hR.2
  let B:=cadInverseTranslationFormula BP BM F
  have hF:=cadUniformBooleanCutFormula_bound R hR.1 hR.2
  have hB:=cadInverseTranslationFormula_bound BP BM F ⟨hBPS,hBPD⟩ ⟨hBMS,hBMD⟩ hF
  let C:=fun (y:Ambient n)(a c l r:ℝ)=>insert 0 (TP (cadTuplePoint y ![a,c,-l])∪TM (cadTuplePoint y ![a,c,r])∪cadUniformBooleanCut R (cadTuplePoint y ![a,c,-l]))
  refine ⟨B,hB.1,hB.2,C,?_,?_⟩
  · intro y a c l r
    have HP:=(hTP (cadTuplePoint y ![a,c,-l])).1
    have HM:=(hTM (cadTuplePoint y ![a,c,r])).1
    have HR:=cadUniformBooleanCut_card R hR.1 hR.2 (cadTuplePoint y ![a,c,-l])
    have h1:=Finset.card_union_le (TP (cadTuplePoint y ![a,c,-l])) (TM (cadTuplePoint y ![a,c,r]))
    have h2:=Finset.card_union_le (TP (cadTuplePoint y ![a,c,-l])∪TM (cadTuplePoint y ![a,c,r])) (cadUniformBooleanCut R (cadTuplePoint y ![a,c,-l]))
    have h3:=Finset.card_insert_le (0:ℝ) (TP (cadTuplePoint y ![a,c,-l])∪TM (cadTuplePoint y ![a,c,r])∪cadUniformBooleanCut R (cadTuplePoint y ![a,c,-l]))
    refine ⟨by unfold C cadMonotoneTranslationCard;omega,?_⟩
    intro z
    unfold B C F
    rw [cadInverseTranslationFormula_exact,(hTP _).2.2 z,(hTM _).2.2 z,cadUniformBooleanCutFormula_exact]
    simp only [Finset.mem_insert,Finset.mem_union]
    tauto
  · intro y hy a c l r hac hDom hSub hg hd hMono
    exact actual_uniform_monotone_translation_receiver A hS hD ha y hy l r a c hac hDom hSub hg hd hMono
      (TP (cadTuplePoint y ![a,c,-l])) (TM (cadTuplePoint y ![a,c,r]))
      (hP _ (Set.mem_univ _)).1 (hM _ (Set.mem_univ _)).1

end
end R604
