module
public import R604.ActualLemma51Uniform
public import R604.ActualLemma52SingleValuedChoices
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
theorem paper_lemma_5_1_uniform_full (n:ℕ):
    ∃pFormula pCount:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃B:SAExpr (n+1),B.size≤pFormula.eval D∧B.degree≤pFormula.eval D∧
      ∃T:Ambient n→Finset ℝ,
        (∀y:Ambient n,(T y).card≤pCount.eval D∧0∈T y∧
          ∀t:ℝ,B.holds (concatAmbient y (scalarPoint t))↔t∈T y)∧
        ∀y∈V,
          (∀a c:ℝ,a<c→Ioo a c⊆S y→(∀t∈Ioo a c,t∉T y)→ScalarLogderPrepared (g y) (Ioo a c) (markerDistance a c) (D+1))∧
          (∀a:ℝ,Ioi a⊆S y→(∀t∈Ioi a,t∉T y)→ScalarLogderPrepared (g y) (Ioi a) (fun t=>t-a) (D+1))∧
          (∀c:ℝ,Iio c⊆S y→(∀t∈Iio c,t∉T y)→ScalarLogderPrepared (g y) (Iio c) (fun t=>c-t) (D+1)):=by
  refine ⟨cadUniformLogFormulaBudgetPoly n,cadUniformLogCardBudgetPoly n,?_⟩
  intro D V S g hS
  exact actual_lemma_5_1_uniform_full hS

theorem paper_lemma_5_2_uniform_full (n:ℕ):
    ∃pFormula pCount pConst:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃B:SAExpr (n+5),B.size≤pFormula.eval D∧B.degree≤pFormula.eval D∧
      ∃C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y∈V,∀a c l r,(C y a c l r).card≤pCount.eval D∧
          ∀q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])↔q∈C y a c l r)∧
        ∀y∈V,∀a c l r,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
          ∀t∈Ioo a c,∃q∈C y a c l r,|g y t-q| ≤ ((pConst.eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:=by
  refine ⟨cadTranslationWitnessBudgetPoly n,cadTranslationAllCandidatesCardPoly n,cadTranslationConstantPoly n,?_⟩
  intro D V S g hS
  exact actual_lemma_5_2_uniform_full hS

theorem paper_lemma_5_2_single_valued_choices (n:ℕ):
    ∃pGraph pConst:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃L:Finset (SAExpr (n+5)),L.card≤pGraph.eval D∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤pGraph.eval D∧B.degree≤pGraph.eval D)∧
      ∀y∈V,∀a c l r,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→(∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
        ∀t∈Ioo a c,∃B∈L,∃q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])∧
          |g y t-q| ≤ ((pConst.eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:=by
  refine ⟨cadTranslationChoiceGraphBudgetPoly n,cadTranslationConstantPoly n,?_⟩
  intro D V S g hS
  exact actual_lemma_5_2_single_valued_choices hS

end
end R604
