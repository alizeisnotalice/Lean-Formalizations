module
public import R604.ActualAffineInverseGraphSyntax

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadInverseSelectedT {n k:ℕ}(σ:ℝ)(b h:Fin k):MvPolynomial (Fin (n+k)) ℝ:=
  MvPolynomial.C σ*(cadTupleVar h-cadTupleVar b)

theorem cadInverseSelectedT_degree {n k:ℕ}(σ:ℝ)(b h:Fin k):(cadInverseSelectedT (n:=n) σ b h).totalDegree≤1:=by
  unfold cadInverseSelectedT
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))

theorem cadInverseSelectedT_eval {n k:ℕ}(σ:ℝ)(b h:Fin k)(y:Ambient n)(v:Fin k→ℝ):
    saEval (cadInverseSelectedT σ b h) (cadTuplePoint y v)=σ*(v h-v b):=by
  unfold cadInverseSelectedT
  simp [saEval,map_sub,map_mul,cadTupleVar,MvPolynomial.eval_X,cadTuplePoint_suffix]

def cadAffineInverseCandidateFormula {n:ℕ}(A:SAExpr (n+2))(σ:ℝ):SAExpr (n+5):=
  cadInverseCandidate A (cadTupleVar 0) (cadTupleVar 1) (cadTupleVar 3) (cadInverseSelectedT σ 2 4)

theorem cadAffineInverseCandidateFormula_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):
    (cadAffineInverseCandidateFormula A σ).size≤D+4∧(cadAffineInverseCandidateFormula A σ).degree≤D+4:=
  cadInverseCandidate_bound A hS hD _ _ _ _ (cadTupleVar_degree _) (cadTupleVar_degree _) (cadTupleVar_degree _) (cadInverseSelectedT_degree _ _ _)

theorem cadAffineInverseCandidateFormula_exact {n:ℕ}(A:SAExpr (n+2))(σ:ℝ)(y:Ambient n)(v:Fin 5→ℝ):
    (cadAffineInverseCandidateFormula A σ).holds (cadTuplePoint y v)↔
      A.holds (cadTuplePoint y ![σ*(v 4-v 2),v 3])∧v 0<σ*(v 4-v 2)∧σ*(v 4-v 2)<v 1:=by
  unfold cadAffineInverseCandidateFormula
  rw [cadInverseCandidate_exact,cadInverseSelectedT_eval,cadTupleVar_eval,cadTupleVar_eval,cadTupleVar_eval]

def cadAffineInverseUniqueMatrix {n:ℕ}(A:SAExpr (n+2))(σ:ℝ):SAExpr (n+6):=
  .disj (.neg (cadInverseCandidate A (cadTupleVar 0) (cadTupleVar 1) (cadTupleVar 3) (cadTupleVar 5)))
    (.eqZero (cadTupleVar 5-cadInverseSelectedT σ 2 4))

theorem cadAffineInverseUniqueMatrix_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):
    (cadAffineInverseUniqueMatrix A σ).size≤D+7∧(cadAffineInverseUniqueMatrix A σ).degree≤D+7:=by
  have H:=cadInverseCandidate_bound A hS hD (cadTupleVar (n:=n) (k:=6) 0) (cadTupleVar 1) (cadTupleVar 3) (cadTupleVar 5)
    (cadTupleVar_degree _) (cadTupleVar_degree _) (cadTupleVar_degree _) (cadTupleVar_degree _)
  simp only [cadAffineInverseUniqueMatrix,SAExpr.size,SAExpr.degree,max_le_iff]
  exact ⟨by omega,by omega,((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadInverseSelectedT_degree _ _ _))).trans (by omega)⟩

theorem cadAffineInverseUniqueMatrix_exact {n:ℕ}(A:SAExpr (n+2))(σ:ℝ)(y:Ambient n)(v:Fin 6→ℝ):
    (cadAffineInverseUniqueMatrix A σ).holds (cadTuplePoint y v)↔
      (A.holds (cadTuplePoint y ![v 5,v 3])∧v 0<v 5∧v 5<v 1→v 5=σ*(v 4-v 2)):=by
  unfold cadAffineInverseUniqueMatrix
  simp only [SAExpr.holds,cadInverseCandidate_exact,cadTupleVar_eval]
  change (¬(_∧_∧_)∨saEval (cadTupleVar (n:=n) (k:=6) 5-cadInverseSelectedT σ 2 4) (cadTuplePoint y v)=0)↔_
  change (¬(_∧_∧_)∨MvPolynomial.eval _ (_-_)=0)↔_
  rw [map_sub]
  change (¬(_∧_∧_)∨saEval (cadTupleVar (n:=n) (k:=6) 5) _-saEval (cadInverseSelectedT σ 2 4) _=0)↔_
  rw [cadTupleVar_eval,cadInverseSelectedT_eval,sub_eq_zero]
  tauto

def cadAffineInverseUniqueFormula {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):SAExpr (n+5):=
  cadForallFormula (cadAffineInverseUniqueMatrix A σ) (cadAffineInverseUniqueMatrix_bound A hS hD σ).1 (cadAffineInverseUniqueMatrix_bound A hS hD σ).2

def cadAffineInverseGraphFormula {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):SAExpr (n+5):=
  .conj (cadAffineInverseCandidateFormula A σ) (cadAffineInverseUniqueFormula A hS hD σ)

def cadAffineInverseGraphBudget (n D:ℕ):ℕ:=D+cadQEBudget (n+5) (D+8)+6

theorem cadAffineInverseGraphFormula_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ):
    (cadAffineInverseGraphFormula A hS hD σ).size≤cadAffineInverseGraphBudget n D∧(cadAffineInverseGraphFormula A hS hD σ).degree≤cadAffineInverseGraphBudget n D:=by
  have H:=cadAffineInverseCandidateFormula_bound A hS hD σ
  have H2:=cadForallFormula_bound (cadAffineInverseUniqueMatrix A σ) (cadAffineInverseUniqueMatrix_bound A hS hD σ).1 (cadAffineInverseUniqueMatrix_bound A hS hD σ).2
  change (cadAffineInverseUniqueFormula A hS hD σ).size≤cadQEBudget (n+5) (D+8)+1∧(cadAffineInverseUniqueFormula A hS hD σ).degree≤cadQEBudget (n+5) (D+8)+1 at H2
  simp only [cadAffineInverseGraphFormula,SAExpr.size,SAExpr.degree,max_le_iff,cadAffineInverseGraphBudget]
  exact ⟨by omega,by omega,by omega⟩

theorem cadAffineInverseGraphFormula_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(σ:ℝ)(y:Ambient n)(α β b z h:ℝ):
    (cadAffineInverseGraphFormula A hS hD σ).holds (cadTuplePoint y ![α,β,b,z,h])↔
       (A.holds (cadTuplePoint y ![σ*(h-b),z])∧α<σ*(h-b)∧σ*(h-b)<β)∧
       ∀t:ℝ,A.holds (cadTuplePoint y ![t,z])∧α<t∧t<β→t=σ*(h-b):=by
  unfold cadAffineInverseGraphFormula
  simp only [SAExpr.holds,cadAffineInverseCandidateFormula_exact]
  apply and_congr_right
  intro _
  unfold cadAffineInverseUniqueFormula
  rw [cadForallFormula_exact]
  apply forall_congr'
  intro t
  rw [cadTuplePoint_append]
  have hV:Fin.lastCases t (![α,β,b,z,h]:Fin 5→ℝ)=![α,β,b,z,h,t]:=by funext i;fin_cases i <;> rfl
  rw [hV,cadAffineInverseUniqueMatrix_exact]
  rfl

end
end R604
