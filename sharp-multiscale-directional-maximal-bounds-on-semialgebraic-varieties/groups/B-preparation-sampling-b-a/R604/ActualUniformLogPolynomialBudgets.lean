module
public import R604.PublicPaperVocabulary
public import R604.ActualUniformLogPreparationOpen

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadDerivativeBudgetPoly

theorem cadDerivativeBudgetPoly_eval (n D:ℕ):(cadDerivativeBudgetPoly n).eval D=cadDerivativeBudget n D:=by
  simp [cadDerivativeBudgetPoly,cadDerivativeBudget,cadDerivativeBudget4,cadDerivativeBudget3,
    cadDerivativeBudget2,cadDerivativeBudget1,cadDerivativeBudget0,Polynomial.eval_comp,cadQEBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformLogQueryBudgetPoly

theorem cadUniformLogQueryBudgetPoly_eval (n D:ℕ):(cadUniformLogQueryBudgetPoly n).eval D=cadUniformLogQueryBudget n D:=by
  simp [cadUniformLogQueryBudgetPoly,cadUniformLogQueryBudget,cadUniformLogTestBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformLogDiffBudgetPoly

theorem cadUniformLogDiffBudgetPoly_eval (n D:ℕ):(cadUniformLogDiffBudgetPoly n).eval D=cadUniformLogDiffBudget n D:=by
  simp [cadUniformLogDiffBudgetPoly,cadUniformLogDiffBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadDerivativeBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformBooleanCutBudgetPoly

theorem cadUniformBooleanCutBudgetPoly_eval (n D:ℕ):(cadUniformBooleanCutBudgetPoly n).eval D=cadUniformBooleanCutBudget n D:=by
  simp [cadUniformBooleanCutBudgetPoly,cadUniformBooleanCutBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadParameterizedCoefficientCutBudgetPoly

theorem cadParameterizedCoefficientCutBudgetPoly_eval (n D:ℕ):(cadParameterizedCoefficientCutBudgetPoly n).eval D=cadParameterizedCoefficientCutBudget n D:=by
  simp [cadParameterizedCoefficientCutBudgetPoly,cadParameterizedCoefficientCutBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformLogRowCardBudgetPoly

theorem cadUniformLogRowCardBudgetPoly_eval (n D:ℕ):(cadUniformLogRowCardBudgetPoly n).eval D=cadUniformLogRowCutCardBudget n D:=by
  simp [cadUniformLogRowCardBudgetPoly,cadUniformLogRowCutCardBudget,cadUniformLogQueryBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformLogRowFormulaBudgetPoly

theorem cadUniformLogRowFormulaBudgetPoly_eval (n D:ℕ):(cadUniformLogRowFormulaBudgetPoly n).eval D=cadUniformLogRowFormulaBudget n D:=by
  simp [cadUniformLogRowFormulaBudgetPoly,cadUniformLogRowFormulaBudget,Polynomial.eval_comp,
    cadUniformBooleanCutBudgetPoly_eval,cadUniformLogQueryBudgetPoly_eval,cadParameterizedCoefficientCutBudgetPoly_eval]

def cadUniformLogCardBudgetPoly (n:ℕ):ℕ[X]:=
  1+(cadUniformLogDiffBudgetPoly n)^2+(cadUniformLogQueryBudgetPoly n)^2+X*(X+1)*cadUniformLogRowCardBudgetPoly n

theorem cadUniformLogCardBudgetPoly_eval (n D:ℕ):(cadUniformLogCardBudgetPoly n).eval D=cadUniformLogCutCardBudget n D:=by
  simp [cadUniformLogCardBudgetPoly,cadUniformLogCutCardBudget,cadUniformLogDiffBudgetPoly_eval,
    cadUniformLogQueryBudgetPoly_eval,cadUniformLogRowCardBudgetPoly_eval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadUniformLogFormulaBudgetPoly

theorem cadUniformLogFormulaBudgetPoly_eval (n D:ℕ):(cadUniformLogFormulaBudgetPoly n).eval D=cadUniformLogCutFormulaBudget n D:=by
  simp [cadUniformLogFormulaBudgetPoly,cadUniformLogCutFormulaBudget,Polynomial.eval_comp,cadUniformBooleanCutBudgetPoly_eval,
    cadUniformLogDiffBudgetPoly_eval,cadUniformLogQueryBudgetPoly_eval,cadUniformLogRowFormulaBudgetPoly_eval]

end
end R604
