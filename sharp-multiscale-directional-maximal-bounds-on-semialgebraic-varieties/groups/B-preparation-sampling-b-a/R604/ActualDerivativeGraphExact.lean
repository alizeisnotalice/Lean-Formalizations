module
public import R604.ActualDerivativeQuantifiedSyntax

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem cadDerivativeForallPoint_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    (y:Ambient n)(t u h eps delta:ℝ):
    (cadDerivativeForallPoint a hS hD).holds (cadTuplePoint y ![t,u,h,eps,delta])↔
      ∀s z:ℝ,(a.holds (cadTuplePoint y ![s,z])∧0<(s-t)^2∧(s-t)^2<delta^2)→(z-u-h*(s-t))^2<eps^2*(s-t)^2:=by
  unfold cadDerivativeForallPoint
  rw [cadForallFormula_exact]
  apply forall_congr'
  intro s
  unfold cadDerivativeForallValue
  erw [cadForallFormula_exact]
  apply forall_congr'
  intro z
  rw [cadTuplePoint_append,cadTuplePoint_append,cadDerivativeMatrix_exact]
  rfl

theorem cadDerivativeExistsDelta_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    (y:Ambient n)(t u h eps:ℝ):
    (cadDerivativeExistsDelta a hS hD).holds (cadTuplePoint y ![t,u,h,eps])↔
      ∃delta:ℝ,0<delta∧∀s z:ℝ,(a.holds (cadTuplePoint y ![s,z])∧0<(s-t)^2∧(s-t)^2<delta^2)→(z-u-h*(s-t))^2<eps^2*(s-t)^2:=by
  unfold cadDerivativeExistsDelta
  rw [cadExistsFormula_exact]
  apply exists_congr
  intro delta
  rw [cadTuplePoint_append]
  have hV:Fin.lastCases delta (![t,u,h,eps]:Fin 4→ℝ)=![t,u,h,eps,delta]:=by funext i;fin_cases i <;> rfl
  rw [hV]
  unfold cadDerivativeDeltaGuard
  simp only [SAExpr.holds,cadDerivativeForallPoint_exact,cadTupleVar,MvPolynomial.eval_X,cadTuplePoint_suffix]
  rfl

theorem cadDerivativeGraphFormula_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    (y:Ambient n)(t u h:ℝ):
    (cadDerivativeGraphFormula a hS hD).holds (cadTuplePoint y ![t,u,h])↔
      a.holds (cadTuplePoint y ![t,u])∧∀eps:ℝ,0<eps→
        ∃delta:ℝ,0<delta∧∀s z:ℝ,(a.holds (cadTuplePoint y ![s,z])∧0<(s-t)^2∧(s-t)^2<delta^2)→(z-u-h*(s-t))^2<eps^2*(s-t)^2:=by
  unfold cadDerivativeGraphFormula
  simp only [SAExpr.holds,cadTupleSelectExpr_exact]
  have hC:(![t,u,h]:Fin 3→ℝ) ∘ (![0,1]:Fin 2→Fin 3)=![t,u]:=by funext i;fin_cases i <;> rfl
  rw [hC]
  apply and_congr_right
  intro _
  unfold cadDerivativeForallEpsilon
  rw [cadForallFormula_exact]
  apply forall_congr'
  intro eps
  rw [cadTuplePoint_append]
  have hV:Fin.lastCases eps (![t,u,h]:Fin 3→ℝ)=![t,u,h,eps]:=by funext i;fin_cases i <;> rfl
  rw [hV]
  unfold cadDerivativeEpsilonGuard
  simp only [SAExpr.holds,cadDerivativeExistsDelta_exact,cadTupleVar,MvPolynomial.eval_X,cadTuplePoint_suffix]
  tauto

end
end R604
