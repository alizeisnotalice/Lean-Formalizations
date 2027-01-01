module
public import R604.ActualDerivativeMatrixSyntax

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadDerivativeBudget0 (D:ℕ):ℕ:=D+12

def cadDerivativeBudget1 (n D:ℕ):ℕ:=cadQEBudget (n+6) (cadDerivativeBudget0 D+1)+1

def cadDerivativeBudget2 (n D:ℕ):ℕ:=cadQEBudget (n+5) (cadDerivativeBudget1 n D+1)+1

def cadDerivativeBudget3 (n D:ℕ):ℕ:=cadQEBudget (n+4) (cadDerivativeBudget2 n D+2)

def cadDerivativeBudget4 (n D:ℕ):ℕ:=cadQEBudget (n+3) (cadDerivativeBudget3 n D+4)+1

def cadDerivativeBudget (n D:ℕ):ℕ:=cadDerivativeBudget4 n D+D+1

def cadDerivativeForallValue {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+6):=
  cadForallFormula (cadDerivativeMatrix a) (M:=cadDerivativeBudget0 D)
    (cadDerivativeMatrix_bound a hS hD).1 ((cadDerivativeMatrix_bound a hS hD).2.trans (by unfold cadDerivativeBudget0;omega))

theorem cadDerivativeForallValue_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeForallValue a hS hD).size≤cadDerivativeBudget1 n D∧(cadDerivativeForallValue a hS hD).degree≤cadDerivativeBudget1 n D:=
  cadForallFormula_bound _ _ _

def cadDerivativeForallPoint {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+5):=
  cadForallFormula (cadDerivativeForallValue a hS hD) (cadDerivativeForallValue_bound a hS hD).1 (cadDerivativeForallValue_bound a hS hD).2

theorem cadDerivativeForallPoint_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeForallPoint a hS hD).size≤cadDerivativeBudget2 n D∧(cadDerivativeForallPoint a hS hD).degree≤cadDerivativeBudget2 n D:=
  cadForallFormula_bound _ _ _

def cadDerivativeDeltaGuard {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+5):=
  .conj (.gtZero (cadTupleVar (k:=5) 4)) (cadDerivativeForallPoint a hS hD)

theorem cadDerivativeDeltaGuard_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeDeltaGuard a hS hD).size≤cadDerivativeBudget2 n D+2∧(cadDerivativeDeltaGuard a hS hD).degree≤cadDerivativeBudget2 n D+2:=by
  have H:=cadDerivativeForallPoint_bound a hS hD
  simp only [cadDerivativeDeltaGuard,SAExpr.size,SAExpr.degree,max_le_iff]
  exact ⟨by omega,(cadTupleVar_degree _).trans (by omega),by omega⟩

def cadDerivativeExistsDelta {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+4):=
  cadExistsFormula (cadDerivativeDeltaGuard a hS hD) (cadDerivativeDeltaGuard_bound a hS hD).1 (cadDerivativeDeltaGuard_bound a hS hD).2

theorem cadDerivativeExistsDelta_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeExistsDelta a hS hD).size≤cadDerivativeBudget3 n D∧(cadDerivativeExistsDelta a hS hD).degree≤cadDerivativeBudget3 n D:=
  cadExistsFormula_bound _ _ _

def cadDerivativeEpsilonGuard {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+4):=
  .disj (.neg (.gtZero (cadTupleVar (k:=4) 3))) (cadDerivativeExistsDelta a hS hD)

theorem cadDerivativeEpsilonGuard_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeEpsilonGuard a hS hD).size≤cadDerivativeBudget3 n D+3∧(cadDerivativeEpsilonGuard a hS hD).degree≤cadDerivativeBudget3 n D+3:=by
  have H:=cadDerivativeExistsDelta_bound a hS hD
  simp only [cadDerivativeEpsilonGuard,SAExpr.size,SAExpr.degree,max_le_iff]
  exact ⟨by omega,(cadTupleVar_degree _).trans (by omega),by omega⟩

def cadDerivativeForallEpsilon {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+3):=
  cadForallFormula (cadDerivativeEpsilonGuard a hS hD) (cadDerivativeEpsilonGuard_bound a hS hD).1 (cadDerivativeEpsilonGuard_bound a hS hD).2

theorem cadDerivativeForallEpsilon_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeForallEpsilon a hS hD).size≤cadDerivativeBudget4 n D∧(cadDerivativeForallEpsilon a hS hD).degree≤cadDerivativeBudget4 n D:=
  cadForallFormula_bound _ _ _

def cadDerivativeGraphFormula {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+3):=
  .conj (a.subst (cadTupleSelect ![0,1])) (cadDerivativeForallEpsilon a hS hD)

theorem cadDerivativeGraphFormula_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeGraphFormula a hS hD).size≤cadDerivativeBudget n D∧(cadDerivativeGraphFormula a hS hD).degree≤cadDerivativeBudget n D:=by
  have H:=cadDerivativeForallEpsilon_bound a hS hD
  simp only [cadDerivativeGraphFormula,SAExpr.size,SAExpr.degree,max_le_iff,SAExpr.subst_size,cadDerivativeBudget]
  refine ⟨by omega,?_,by omega⟩
  exact ((a.subst_degree _ (L:=1) (cadTupleSelect_degree _)).trans (by simpa using hD)).trans (by omega)

end
end R604
