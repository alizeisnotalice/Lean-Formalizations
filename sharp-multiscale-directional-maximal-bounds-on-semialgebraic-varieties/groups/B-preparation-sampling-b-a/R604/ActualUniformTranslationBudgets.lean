module
public import R604.PublicPaperVocabulary
public import R604.ActualUniformTranslationCandidates

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadAffineInverseGraphBudgetPoly

theorem cadAffineInverseGraphBudgetPoly_eval (n D:ℕ):(cadAffineInverseGraphBudgetPoly n).eval D=cadAffineInverseGraphBudget n D:=by
  simp [cadAffineInverseGraphBudgetPoly,cadAffineInverseGraphBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadMonotoneTranslationComplexityPoly

theorem cadMonotoneTranslationComplexityPoly_eval (n D:ℕ):(cadMonotoneTranslationComplexityPoly n).eval D=cadMonotoneTranslationComplexity n D:=by
  simp [cadMonotoneTranslationComplexityPoly,cadMonotoneTranslationComplexity,Polynomial.eval_comp,cadAffineInverseGraphBudgetPoly_eval,cadQEBudgetPoly_eval,cadUniformLogFormulaBudgetPoly_eval,cadUniformBooleanCutBudgetPoly_eval]

def cadMonotoneTranslationCardPoly (n:ℕ):ℕ[X]:=
  let E:=cadAffineInverseGraphBudgetPoly n
  1+2*(cadUniformLogCardBudgetPoly (n+3)).comp E+((cadQEBudgetPoly (n+4)).comp E)^2

theorem cadMonotoneTranslationCardPoly_eval (n D:ℕ):(cadMonotoneTranslationCardPoly n).eval D=cadMonotoneTranslationCard n D:=by
  simp [cadMonotoneTranslationCardPoly,cadMonotoneTranslationCard,Polynomial.eval_comp,cadAffineInverseGraphBudgetPoly_eval,cadQEBudgetPoly_eval,cadUniformLogCardBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadDerivativeSignQueryBudgetPoly

theorem cadDerivativeSignQueryBudgetPoly_eval (n D:ℕ):(cadDerivativeSignQueryBudgetPoly n).eval D=cadDerivativeSignQueryBudget n D:=by
  simp [cadDerivativeSignQueryBudgetPoly,cadDerivativeSignQueryBudget,Polynomial.eval_comp,cadDerivativeBudgetPoly_eval,cadQEBudgetPoly_eval]

def cadDerivativeSignCutCardPoly (n:ℕ):ℕ[X]:=2*(cadDerivativeSignQueryBudgetPoly n)^2

theorem cadDerivativeSignCutCardPoly_eval (n D:ℕ):(cadDerivativeSignCutCardPoly n).eval D=cadDerivativeSignCutCard n D:=by
  simp [cadDerivativeSignCutCardPoly,cadDerivativeSignCutCard,cadDerivativeSignQueryBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadDerivativeSignCutComplexityPoly

theorem cadDerivativeSignCutComplexityPoly_eval (n D:ℕ):(cadDerivativeSignCutComplexityPoly n).eval D=cadDerivativeSignCutComplexity n D:=by
  simp [cadDerivativeSignCutComplexityPoly,cadDerivativeSignCutComplexity,Polynomial.eval_comp,cadUniformBooleanCutBudgetPoly_eval,cadDerivativeSignQueryBudgetPoly_eval]

def cadTranslationAllCandidatesCardPoly (n:ℕ):ℕ[X]:=(cadDerivativeSignCutCardPoly n+2)^2*(cadMonotoneTranslationCardPoly n+2)

theorem cadTranslationAllCandidatesCardPoly_eval (n D:ℕ):(cadTranslationAllCandidatesCardPoly n).eval D=cadTranslationAllCandidatesCard n D:=by
  simp [cadTranslationAllCandidatesCardPoly,cadTranslationAllCandidatesCard,cadDerivativeSignCutCardPoly_eval,cadMonotoneTranslationCardPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadTranslationWitnessBudgetPoly

theorem cadTranslationWitnessBudgetPoly_eval (n D:ℕ):(cadTranslationWitnessBudgetPoly n).eval D=
    cadTranslationWitnessBudget n D (cadMonotoneTranslationComplexity n D) (cadDerivativeSignCutComplexity n D):=by
  simp [cadTranslationWitnessBudgetPoly,cadTranslationWitnessBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadMonotoneTranslationComplexityPoly_eval,cadDerivativeSignCutComplexityPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadTranslationConstantPoly

theorem cadTranslationConstantPoly_eval (n D:ℕ):(((cadTranslationConstantPoly n).eval D:ℕ):ℝ)=scalarLogderConstant (cadAffineInverseGraphBudget n D+1):=by
  unfold scalarLogderConstant cadTranslationConstantPoly
  simp [cadAffineInverseGraphBudgetPoly_eval]

end
end R604
