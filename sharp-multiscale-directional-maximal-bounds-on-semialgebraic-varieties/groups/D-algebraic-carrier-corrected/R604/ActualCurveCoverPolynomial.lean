module
public import R604.ActualJointCurveCover
public import R604.ActualUniformLogPolynomialBudgets
public import R604.ActualOneParameterGroupCoordinates

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def scalarAnalyticCutBudgetPoly:ℕ[X]:=
  let M:ℕ[X]:=X^2+X
  (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*((X+1)*(2*M^2))

def algebraicLogCutBudgetPoly:ℕ[X]:=
  let M:ℕ[X]:=X
  (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(8*(3*M+1)^2+(M+1)*M+2*(M+1)^2)

def scalarLogderCutBudgetPoly:ℕ[X]:=
  1+scalarAnalyticCutBudgetPoly+algebraicLogCutBudgetPoly.comp (X^2)

theorem scalarLogderCutBudgetPoly_eval (D:ℕ):scalarLogderCutBudgetPoly.eval D=scalarLogderCutBudget D:=by
  simp [scalarLogderCutBudgetPoly,scalarAnalyticCutBudgetPoly,algebraicLogCutBudgetPoly,
    scalarLogderCutBudget,scalarAnalyticCutBudget,algebraicLogCutBudget,Polynomial.eval_comp]

def curvePivotCutBudgetPoly (n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly 1)^2+
  Polynomial.C n*scalarLogderCutBudgetPoly+
  Polynomial.C n*((cadQEBudgetPoly 1).comp (X+2))^2+
  Polynomial.C (n*n)*((cadExistBlockBudgetPoly 1 2).comp (2*X+4))^2

theorem curvePivotCutBudgetPoly_eval (n D:ℕ):(curvePivotCutBudgetPoly n).eval D=curvePivotCutBudget n D:=by
  simp [curvePivotCutBudgetPoly,curvePivotCutBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,
    cadExistBlockBudgetPoly_eval,scalarLogderCutBudgetPoly_eval]

def curveRatioBudgetPoly:ℕ[X]:=(cadExistBlockBudgetPoly 2 2).comp (2*(X+4)+4)

theorem curveRatioBudgetPoly_eval (D:ℕ):curveRatioBudgetPoly.eval D=curveRatioBudget D:=by
  simp [curveRatioBudgetPoly,curveRatioBudget,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]

def curveDerivativeBudgetPoly:ℕ[X]:=(cadQEBudgetPoly 2).comp (cadDerivativeBudgetPoly 0)

theorem curveDerivativeBudgetPoly_eval (D:ℕ):curveDerivativeBudgetPoly.eval D=curveDerivativeBudget D:=by
  simp [curveDerivativeBudgetPoly,curveDerivativeBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadDerivativeBudgetPoly_eval]

def curveChainStepBudgetPoly:ℕ[X]:=curveRatioBudgetPoly.comp curveDerivativeBudgetPoly

theorem curveChainStepBudgetPoly_eval (D:ℕ):curveChainStepBudgetPoly.eval D=curveChainStepBudget D:=by
  simp [curveChainStepBudgetPoly,curveChainStepBudget,Polynomial.eval_comp,curveRatioBudgetPoly_eval,curveDerivativeBudgetPoly_eval]

def curveChainCoverBudgetPoly (n:ℕ):ℕ→ℕ[X]
  | 0=>1
  | k+1=>2*((curvePivotCutBudgetPoly n).comp curveDerivativeBudgetPoly+1)*
    ((curveChainCoverBudgetPoly n k).comp curveChainStepBudgetPoly+1)

theorem curveChainCoverBudgetPoly_eval (n k D:ℕ):(curveChainCoverBudgetPoly n k).eval D=curveChainCoverBudget n k D:=by
  induction k generalizing D with
  | zero=>simp [curveChainCoverBudgetPoly,curveChainCoverBudget]
  | succ k ih=>
    simp [curveChainCoverBudgetPoly,curveChainCoverBudget,Polynomial.eval_comp,curvePivotCutBudgetPoly_eval,
      curveDerivativeBudgetPoly_eval,curveChainStepBudgetPoly_eval,ih]

def curveDirectionCoverBudgetPoly (n:ℕ):ℕ[X]:=
  2*(curvePivotCutBudgetPoly n+1)*((curveChainCoverBudgetPoly n n).comp curveRatioBudgetPoly+1)

theorem curveDirectionCoverBudgetPoly_eval (n D:ℕ):(curveDirectionCoverBudgetPoly n).eval D=curveDirectionCoverBudget n D:=by
  simp [curveDirectionCoverBudgetPoly,curveDirectionCoverBudget,Polynomial.eval_comp,curvePivotCutBudgetPoly_eval,
    curveChainCoverBudgetPoly_eval,curveRatioBudgetPoly_eval]

def curveGroupCoverBudgetPoly (n s:ℕ):ℕ[X]:=
  ((curveDirectionCoverBudgetPoly n).comp ((cadExistBlockBudgetPoly 2 (s*n)).comp (X+2)))^s

theorem curveGroupCoverBudgetPoly_eval (n s D:ℕ):(curveGroupCoverBudgetPoly n s).eval D=
    (curveDirectionCoverBudget n (curveGroupCoordinateBudget n s D))^s:=by
  simp [curveGroupCoverBudgetPoly,curveGroupCoordinateBudget,Polynomial.eval_comp,curveDirectionCoverBudgetPoly_eval]

end
end R604
