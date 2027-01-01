module
public import R604.ActualUniformDerivativePartitions

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadTranslationEndTest {n:ℕ}(Z:SAExpr (n+1))(i:Fin 7):SAExpr (n+7):=
  .disj (Z.subst (cadTupleSelect ![i])) (.disj (.eqZero (cadTupleVar i-cadTupleVar 0)) (.eqZero (cadTupleVar i-cadTupleVar 1)))

theorem cadTranslationEndTest_bound {n E:ℕ}(Z:SAExpr (n+1))(hZ:Z.size≤E∧Z.degree≤E)(i:Fin 7):
    (cadTranslationEndTest Z i).size≤E+4∧(cadTranslationEndTest Z i).degree≤E+4:=by
  simp only [cadTranslationEndTest,SAExpr.size,SAExpr.degree,SAExpr.subst_size,max_le_iff]
  refine ⟨by omega,?_,?_,?_⟩
  · exact ((Z.subst_degree _ (cadTupleSelect_degree _) (L:=1)).trans (by simpa using hZ.2)).trans (by omega)
  · exact ((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))).trans (by omega)
  · exact ((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))).trans (by omega)

theorem cadTranslationEndTest_exact {n:ℕ}(Z:SAExpr (n+1))(i:Fin 7)(y:Ambient n)(v:Fin 7→ℝ):
    (cadTranslationEndTest Z i).holds (cadTuplePoint y v)↔Z.holds (concatAmbient y (scalarPoint (v i)))∨v i=v 0∨v i=v 1:=by
  unfold cadTranslationEndTest
  simp only [SAExpr.holds,cadTupleSelectExpr_exact]
  have h:cadTuplePoint y (v∘(![i]:Fin 1→Fin 7))=concatAmbient y (scalarPoint (v i)):=by
    unfold cadTuplePoint
    congr 1
    ext j;fin_cases j;rfl
  rw [h]
  change _∨saEval (cadTupleVar i-cadTupleVar 0) _=0∨saEval (cadTupleVar i-cadTupleVar 1) _=0↔_
  simp [saEval,map_sub,sub_eq_zero,cadTupleVar,cadTuplePoint_suffix]

def cadTranslationMidpoint {n:ℕ}:MvPolynomial (Fin (n+7)) ℝ:=
  MvPolynomial.C (1/2:ℝ)*(cadTupleVar 5+cadTupleVar 6)

theorem cadTranslationMidpoint_degree {n:ℕ}:(cadTranslationMidpoint (n:=n)).totalDegree≤1:=by
  unfold cadTranslationMidpoint
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))

theorem cadTranslationMidpoint_eval {n:ℕ}(y:Ambient n)(v:Fin 7→ℝ):
    saEval cadTranslationMidpoint (cadTuplePoint y v)=(v 5+v 6)/2:=by
  simp [cadTranslationMidpoint,saEval,map_mul,map_add,cadTupleVar,cadTuplePoint_suffix]
  ring

def cadTranslationWitnessMatrix {n:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1)):SAExpr (n+7):=
  .conj (cadTranslationEndTest Z 5) (.conj (cadTranslationEndTest Z 6)
    (.disj (A.subst (cadGraphSubstTwo (cadTupleVar 5) (cadTupleVar 4)))
      (.disj (A.subst (cadGraphSubstTwo cadTranslationMidpoint (cadTupleVar 4)))
        (B.subst (cadTupleSelect ![5,6,2,3,4])))))

theorem cadTranslationWitnessMatrix_bound {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F):
    (cadTranslationWitnessMatrix A B Z).size≤2*D+E+2*F+12∧(cadTranslationWitnessMatrix A B Z).degree≤2*D+E+2*F+12:=by
  have H1:=cadTranslationEndTest_bound Z hZ 5
  have H2:=cadTranslationEndTest_bound Z hZ 6
  have H3:=(A.subst_degree (cadGraphSubstTwo (cadTupleVar (n:=n) (k:=7) 5) (cadTupleVar 4)) (L:=1) (cadGraphSubstTwo_degree _ _ (cadTupleVar_degree _) (cadTupleVar_degree _))).trans (by simpa using hA.2)
  have H4:=(A.subst_degree (cadGraphSubstTwo (cadTranslationMidpoint (n:=n)) (cadTupleVar 4)) (L:=1) (cadGraphSubstTwo_degree _ _ cadTranslationMidpoint_degree (cadTupleVar_degree _))).trans (by simpa using hA.2)
  have H5:=(B.subst_degree (cadTupleSelect (![5,6,2,3,4]:Fin 5→Fin 7)) (L:=1) (cadTupleSelect_degree _)).trans (by simpa using hB.2)
  simp only [cadTranslationWitnessMatrix,SAExpr.size,SAExpr.degree,SAExpr.subst_size,max_le_iff]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem cadTranslationWitnessMatrix_exact {n:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))(y:Ambient n)(v:Fin 7→ℝ):
    (cadTranslationWitnessMatrix A B Z).holds (cadTuplePoint y v)↔
      (Z.holds (concatAmbient y (scalarPoint (v 5)))∨v 5=v 0∨v 5=v 1)∧
      (Z.holds (concatAmbient y (scalarPoint (v 6)))∨v 6=v 0∨v 6=v 1)∧
      (A.holds (cadTuplePoint y ![v 5,v 4])∨A.holds (cadTuplePoint y ![(v 5+v 6)/2,v 4])∨B.holds (cadTuplePoint y ![v 5,v 6,v 2,v 3,v 4])):=by
  simp only [cadTranslationWitnessMatrix,SAExpr.holds,cadTranslationEndTest_exact,cadGraphSubstTwo_exact,cadTupleVar_eval,cadTranslationMidpoint_eval,cadTupleSelectExpr_exact]
  have he:v∘(![5,6,2,3,4]:Fin 5→Fin 7)=![v 5,v 6,v 2,v 3,v 4]:=by funext i;fin_cases i <;> rfl
  rw [he]

end
end R604
