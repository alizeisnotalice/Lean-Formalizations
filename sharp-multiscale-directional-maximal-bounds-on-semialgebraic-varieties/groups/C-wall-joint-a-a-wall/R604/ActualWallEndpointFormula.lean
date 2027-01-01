module
public import R604.PublicPaperVocabulary
public import R604.ActualWallEndpointGeometry
public import R604.ActualCADFormulaBinders
public import R604.ActualQuantitativeFiniteVectorGraphs

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def wallSubstOne {m k:ℕ}(i:Fin k):Fin (m+1)→MvPolynomial (Fin (m+k)) ℝ:=
  Fin.addCases (fun j=>MvPolynomial.X (Fin.castAdd k j)) (fun _=>cadTupleVar i)

theorem wallSubstOne_degree {m k:ℕ}(i:Fin k)(j:Fin (m+1)):(wallSubstOne i j).totalDegree≤1:=by
  induction j using Fin.addCases <;> simp [wallSubstOne,cadTupleVar]

theorem wallSubstOne_eval {m k:ℕ}(i:Fin k)(y:Ambient m)(v:Fin k→ℝ):
    saPolynomialMap (wallSubstOne i) (cadTuplePoint y v)=concatAmbient y (scalarPoint (v i)):=by
  ext j
  induction j using Fin.addCases with
  | left j=>simp [saPolynomialMap,wallSubstOne,saEval,cadTuplePoint_base,concatAmbient]
  | right j=>fin_cases j; simp [saPolynomialMap,wallSubstOne,cadTupleVar_eval,concatAmbient,scalarPoint]

def wallEndpointMatrix {m:ℕ}(A:SAExpr (m+1)):SAExpr (m+3):=
  .disj (.neg (.conj (.gtZero (cadTupleVar 2-cadTupleVar 0)) (.gtZero (cadTupleVar 1-cadTupleVar 2))))
    (A.subst (wallSubstOne 2))

theorem wallEndpointMatrix_bound {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D):
    (wallEndpointMatrix A).size≤D+5∧(wallEndpointMatrix A).degree≤D+5:=by
  have H:=SAExpr.subst_degree _ (wallSubstOne_degree (m:=m) (2:Fin 3)) A
  have h1:(cadTupleVar (n:=m) (k:=3) 2-cadTupleVar 0).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
  have h2:(cadTupleVar (n:=m) (k:=3) 1-cadTupleVar 2).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
  simp only [wallEndpointMatrix,SAExpr.size,SAExpr.subst_size,SAExpr.degree,max_le_iff,Nat.mul_one] at *
  omega

theorem wallEndpointMatrix_exact {m:ℕ}(A:SAExpr (m+1))(y:Ambient m)(a c t:ℝ):
    (wallEndpointMatrix A).holds (cadTuplePoint y ![a,c,t])↔
      (a<t∧t<c→A.holds (concatAmbient y (scalarPoint t))):=by
  unfold wallEndpointMatrix
  simp only [SAExpr.holds,SAExpr.subst_holds,wallSubstOne_eval]
  change (¬(0<saEval (cadTupleVar 2-cadTupleVar 0) (cadTuplePoint y ![a,c,t])∧
    0<saEval (cadTupleVar 1-cadTupleVar 2) (cadTuplePoint y ![a,c,t]))∨_)↔_
  have H:∀i j:Fin 3,saEval (cadTupleVar i-cadTupleVar j) (cadTuplePoint y ![a,c,t])=![a,c,t] i-![a,c,t] j:=by
    intro i j
    change MvPolynomial.eval _ (_-_)=_
    rw [map_sub]
    exact congrArg₂ Sub.sub (cadTupleVar_eval _ _ _) (cadTupleVar_eval _ _ _)
  rw [H,H]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,sub_pos]
  tauto

def wallEndpointFormula {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D):SAExpr (m+2):=
  .conj (.conj (.gtZero (cadTupleVar 1-cadTupleVar 0))
    (.conj (.neg (A.subst (wallSubstOne 0))) (.neg (A.subst (wallSubstOne 1)))))
    (cadForallFormula (wallEndpointMatrix A) (wallEndpointMatrix_bound A hS hD).1 (wallEndpointMatrix_bound A hS hD).2)

-- Source declaration relocated unchanged to PublicPaperVocabulary: wallEndpointBudgetPoly

theorem wallEndpointFormula_bound {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D):
    (wallEndpointFormula A hS hD).size≤(wallEndpointBudgetPoly m).eval D∧
    (wallEndpointFormula A hS hD).degree≤(wallEndpointBudgetPoly m).eval D:=by
  have H:=cadForallFormula_bound (wallEndpointMatrix A) (wallEndpointMatrix_bound A hS hD).1 (wallEndpointMatrix_bound A hS hD).2
  change _≤cadQEBudget (m+2) (D+6)+1 ∧ _≤cadQEBudget (m+2) (D+6)+1 at H

  have h1:=SAExpr.subst_degree _ (wallSubstOne_degree (m:=m) (0:Fin 2)) A
  have h2:=SAExpr.subst_degree _ (wallSubstOne_degree (m:=m) (1:Fin 2)) A
  have h3:(cadTupleVar (n:=m) (k:=2) 1-cadTupleVar 0).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
  simp only [wallEndpointFormula,wallEndpointBudgetPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_X,Polynomial.eval_ofNat,cadQEBudgetPoly_eval,SAExpr.size,SAExpr.subst_size,SAExpr.degree,max_le_iff,Nat.mul_one] at *
  omega

theorem wallEndpointFormula_exact {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D)
    (y:Ambient m)(a c:ℝ):
    (wallEndpointFormula A hS hD).holds (cadTuplePoint y ![a,c])↔
      maximalWallInterval {t|A.holds (concatAmbient y (scalarPoint t))} a c:=by
  unfold wallEndpointFormula maximalWallInterval
  simp only [SAExpr.holds,SAExpr.subst_holds,wallSubstOne_eval]
  have H:saEval (cadTupleVar 1-cadTupleVar 0) (cadTuplePoint y ![a,c])=c-a:=by
    change MvPolynomial.eval _ (_-_)=_
    rw [map_sub]
    exact congrArg₂ Sub.sub (cadTupleVar_eval _ _ _) (cadTupleVar_eval _ _ _)
  change ((0<saEval (cadTupleVar 1-cadTupleVar 0) (cadTuplePoint y ![a,c]))∧_)∧_↔_
  rw [H,sub_pos]
  have HG:(cadForallFormula (wallEndpointMatrix A) (wallEndpointMatrix_bound A hS hD).1
      (wallEndpointMatrix_bound A hS hD).2).holds (cadTuplePoint y ![a,c])↔
      Ioo a c⊆{t|A.holds (concatAmbient y (scalarPoint t))}:=by
    rw [cadForallFormula_exact]
    constructor
    · intro h t ht
      have H:=h t
      rw [cadTuplePoint_append,show Fin.lastCases t (![a,c]:Fin 2→ℝ)=![a,c,t] by funext i;fin_cases i <;> rfl,wallEndpointMatrix_exact] at H
      exact H ht
    · intro h t
      rw [cadTuplePoint_append,show Fin.lastCases t (![a,c]:Fin 2→ℝ)=![a,c,t] by funext i;fin_cases i <;> rfl,wallEndpointMatrix_exact]
      exact fun ht=>h ht
  rw [HG]
  tauto

end
end R604
