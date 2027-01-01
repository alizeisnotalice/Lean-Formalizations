module
public import R604.ActualUniformTranslationBudgets

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Original Lemma 5.2 in full joint fixed-dimensional semialgebraic
scope. The candidate values are independent of the tested t, admit a
single semialgebraic relation including ORIGINAL l,r and chart a,c,
and have actual polynomial cardinality, complexity and inequality
constant. Arbitrary real coefficients and all true graph parameters
are admitted. Differentiability on the chart suffices, hence the
original analytic case is included. -/
theorem actual_lemma_5_2_uniform_full {n D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)):
    ∃B:SAExpr (n+5),B.size≤(cadTranslationWitnessBudgetPoly n).eval D∧B.degree≤(cadTranslationWitnessBudgetPoly n).eval D∧
      ∃C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y∈V,∀a c l r,(C y a c l r).card≤(cadTranslationAllCandidatesCardPoly n).eval D∧
          ∀q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])↔q∈C y a c l r)∧
        ∀y∈V,∀a c l r,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
          ∀t∈Ioo a c,∃q∈C y a c l r,|g y t-q| ≤ (((cadTranslationConstantPoly n).eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:=by
  obtain ⟨A,hAS,hAD,ha⟩:=hS
  obtain ⟨B0,hB0S,hB0D,C0,hC0,hTrans⟩:=actual_uniform_monotone_translation_family A hAS hAD ha
  let Z:=cadDerivativeSignCutFormula A hAS hAD
  have hZ:=cadDerivativeSignCutFormula_bound A hAS hAD
  let B:=cadTranslationWitnessFormula A B0 Z ⟨hAS,hAD⟩ ⟨hB0S,hB0D⟩ hZ
  let C:=cadTranslationAllCandidates A hAS hAD S g C0
  have hB:=cadTranslationWitnessFormula_bound A B0 Z ⟨hAS,hAD⟩ ⟨hB0S,hB0D⟩ hZ
  rw [←cadTranslationWitnessBudgetPoly_eval] at hB
  refine ⟨B,hB.1,hB.2,C,?_,?_⟩
  · intro y hy a c l r
    refine ⟨?_,?_⟩
    · rw [cadTranslationAllCandidatesCardPoly_eval]
      exact cadTranslationAllCandidates_card A hAS hAD S g C0 (fun y a c l r=>(hC0 y a c l r).1) y a c l r
    · intro q
      unfold B C
      rw [cadTranslationWitnessFormula_exact]
      exact (cadTranslationAllCandidates_exact A hAS hAD ha B0 C0 (fun y a c l r q=>(hC0 y a c l r).2 q) y hy a c l r q).symm
  · intro y hy a c l r hac hDom hSub hg t ht
    rw [cadTranslationConstantPoly_eval]
    let T:=cadDerivativeSignCut A hAS hAD y
    let E:=cadTranslationEnds A hAS hAD y a c
    have hZero:0≤scalarLogderConstant (cadAffineInverseGraphBudget n D+1)*markerDistance l r t * |deriv (g y) t|:=
      mul_nonneg (mul_nonneg (by unfold scalarLogderConstant;positivity) (markerDistance_pos (hSub ht)).le) (abs_nonneg _)
    by_cases hT:t∈T
    · refine ⟨g y t,?_,by rw [sub_self,abs_zero];exact hZero⟩
      have hE:t∈E:=Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hT)
      unfold C cadTranslationAllCandidates
      apply Finset.mem_biUnion.mpr
      refine ⟨(t,t),Finset.mem_product.mpr ⟨hE,hE⟩,?_⟩
      unfold cadTranslationPairCandidates
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact (cadTranslationGraphValue_exact S g y t _).mpr ⟨hDom ht,rfl⟩
    obtain ⟨α,hα,β,hβ,ht',hSub',hNo'⟩:=actual_cut_interval T ht hT
    have hDom':Ioo α β⊆S y:=hSub'.trans hDom
    have hS':Ioo α β⊆Ioo l r:=hSub'.trans hSub
    have hDiff':∀u∈Ioo α β,DifferentiableAt ℝ (g y) u:=fun u hu=>hg u (hSub' hu)
    rcases actual_uniform_derivative_partition A hAS hAD ha y hy (ht'.1.trans ht'.2) hDom' hDiff' hNo' with hConst|⟨hNon,hMono⟩
    · let q:=g y ((α+β)/2)
      refine ⟨q,?_,?_⟩
      · unfold C cadTranslationAllCandidates
        apply Finset.mem_biUnion.mpr
        refine ⟨(α,β),Finset.mem_product.mpr ⟨hα,hβ⟩,?_⟩
        unfold cadTranslationPairCandidates
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        have H:(α+β)/2∈Ioo α β:=⟨by linarith [ht'.1,ht'.2],by linarith [ht'.1,ht'.2]⟩
        exact (cadTranslationGraphValue_exact S g y _ _).mpr ⟨hDom' H,rfl⟩
      · unfold q
        rw [hConst t ht',sub_self,abs_zero]
        exact hZero
    obtain ⟨q,hq,hW⟩:=hTrans y hy α β l r (ht'.1.trans ht'.2) hDom' hS'
      (fun u hu=>(hDiff' u hu).hasDerivAt) hNon hMono t ht'
    refine ⟨q,?_,hW⟩
    unfold C cadTranslationAllCandidates
    apply Finset.mem_biUnion.mpr
    exact ⟨(α,β),Finset.mem_product.mpr ⟨hα,hβ⟩,Finset.mem_union_right _ hq⟩

end
end R604
