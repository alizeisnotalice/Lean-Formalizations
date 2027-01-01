module
public import R604.ActualUniformLogPreparationOpen

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadDerivativeBudgetPoly (n:ℕ):ℕ[X]:=
  let b0:ℕ[X]:=X+12
  let b1:ℕ[X]:=(cadQEBudgetPoly (n+6)).comp (b0+1)+1
  let b2:ℕ[X]:=(cadQEBudgetPoly (n+5)).comp (b1+1)+1
  let b3:ℕ[X]:=(cadQEBudgetPoly (n+4)).comp (b2+2)
  let b4:ℕ[X]:=(cadQEBudgetPoly (n+3)).comp (b3+4)+1
  b4+X+1

theorem cadDerivativeBudgetPoly_eval (n D:ℕ):(cadDerivativeBudgetPoly n).eval D=cadDerivativeBudget n D:=by
  simp [cadDerivativeBudgetPoly,cadDerivativeBudget,cadDerivativeBudget4,cadDerivativeBudget3,
    cadDerivativeBudget2,cadDerivativeBudget1,cadDerivativeBudget0,Polynomial.eval_comp,cadQEBudgetPoly_eval]

def cadUniformLogQueryBudgetPoly (n:ℕ):ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (X+(6*X+10)+1)

theorem cadUniformLogQueryBudgetPoly_eval (n D:ℕ):(cadUniformLogQueryBudgetPoly n).eval D=cadUniformLogQueryBudget n D:=by
  simp [cadUniformLogQueryBudgetPoly,cadUniformLogQueryBudget,cadUniformLogTestBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

def cadUniformLogDiffBudgetPoly (n:ℕ):ℕ[X]:=(cadQEBudgetPoly (n+1)).comp ((cadQEBudgetPoly (n+2)).comp (cadDerivativeBudgetPoly n))

theorem cadUniformLogDiffBudgetPoly_eval (n D:ℕ):(cadUniformLogDiffBudgetPoly n).eval D=cadUniformLogDiffBudget n D:=by
  simp [cadUniformLogDiffBudgetPoly,cadUniformLogDiffBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadDerivativeBudgetPoly_eval]

def cadUniformBooleanCutBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (2*(X+1)+6)
  1+X*(B+1)+B

theorem cadUniformBooleanCutBudgetPoly_eval (n D:ℕ):(cadUniformBooleanCutBudgetPoly n).eval D=cadUniformBooleanCutBudget n D:=by
  simp [cadUniformBooleanCutBudgetPoly,cadUniformBooleanCutBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

def cadParameterizedCoefficientCutBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (2*(X+1)+6)
  1+(X+1)*(B+1)+B

theorem cadParameterizedCoefficientCutBudgetPoly_eval (n D:ℕ):(cadParameterizedCoefficientCutBudgetPoly n).eval D=cadParameterizedCoefficientCutBudget n D:=by
  simp [cadParameterizedCoefficientCutBudgetPoly,cadParameterizedCoefficientCutBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]

def cadUniformLogRowCardBudgetPoly (n:ℕ):ℕ[X]:=(2*X+1)*(2*X)+5*(cadUniformLogQueryBudgetPoly n)^2

theorem cadUniformLogRowCardBudgetPoly_eval (n D:ℕ):(cadUniformLogRowCardBudgetPoly n).eval D=cadUniformLogRowCutCardBudget n D:=by
  simp [cadUniformLogRowCardBudgetPoly,cadUniformLogRowCutCardBudget,cadUniformLogQueryBudgetPoly_eval]

def cadUniformLogRowFormulaBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogQueryBudgetPoly n)
  (cadParameterizedCoefficientCutBudgetPoly n).comp (2*X)+5*(B+1)+2+B

theorem cadUniformLogRowFormulaBudgetPoly_eval (n D:ℕ):(cadUniformLogRowFormulaBudgetPoly n).eval D=cadUniformLogRowFormulaBudget n D:=by
  simp [cadUniformLogRowFormulaBudgetPoly,cadUniformLogRowFormulaBudget,Polynomial.eval_comp,
    cadUniformBooleanCutBudgetPoly_eval,cadUniformLogQueryBudgetPoly_eval,cadParameterizedCoefficientCutBudgetPoly_eval]

def cadUniformLogCardBudgetPoly (n:ℕ):ℕ[X]:=
  1+(cadUniformLogDiffBudgetPoly n)^2+(cadUniformLogQueryBudgetPoly n)^2+X*(X+1)*cadUniformLogRowCardBudgetPoly n

theorem cadUniformLogCardBudgetPoly_eval (n D:ℕ):(cadUniformLogCardBudgetPoly n).eval D=cadUniformLogCutCardBudget n D:=by
  simp [cadUniformLogCardBudgetPoly,cadUniformLogCutCardBudget,cadUniformLogDiffBudgetPoly_eval,
    cadUniformLogQueryBudgetPoly_eval,cadUniformLogRowCardBudgetPoly_eval]

def cadUniformLogFormulaBudgetPoly (n:ℕ):ℕ[X]:=
  6+(cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogDiffBudgetPoly n)+
  (cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogQueryBudgetPoly n)+X*(X+1)*(cadUniformLogRowFormulaBudgetPoly n+1)+cadUniformLogRowFormulaBudgetPoly n

theorem cadUniformLogFormulaBudgetPoly_eval (n D:ℕ):(cadUniformLogFormulaBudgetPoly n).eval D=cadUniformLogCutFormulaBudget n D:=by
  simp [cadUniformLogFormulaBudgetPoly,cadUniformLogCutFormulaBudget,Polynomial.eval_comp,cadUniformBooleanCutBudgetPoly_eval,
    cadUniformLogDiffBudgetPoly_eval,cadUniformLogQueryBudgetPoly_eval,cadUniformLogRowFormulaBudgetPoly_eval]

end
end R604
