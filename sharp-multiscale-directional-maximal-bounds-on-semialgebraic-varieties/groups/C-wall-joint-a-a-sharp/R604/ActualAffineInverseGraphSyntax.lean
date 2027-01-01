module
public import R604.ActualLemma51Uniform

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadGraphSubstTwo {n k:ℕ}(p q:MvPolynomial (Fin (n+k)) ℝ):Fin (n+2)→MvPolynomial (Fin (n+k)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd k i)) ![p,q]

theorem cadGraphSubstTwo_degree {n k:ℕ}(p q:MvPolynomial (Fin (n+k)) ℝ)(hp:p.totalDegree≤1)(hq:q.totalDegree≤1)(i:Fin (n+2)):
    (cadGraphSubstTwo p q i).totalDegree≤1:=by
  induction i using Fin.addCases with
  | left i=>simp [cadGraphSubstTwo]
  | right i=>fin_cases i <;> simp [cadGraphSubstTwo,hp,hq]

theorem cadGraphSubstTwo_eval {n k:ℕ}(p q:MvPolynomial (Fin (n+k)) ℝ)(y:Ambient n)(v:Fin k→ℝ):
    saPolynomialMap (cadGraphSubstTwo p q) (cadTuplePoint y v)=cadTuplePoint y ![saEval p (cadTuplePoint y v),saEval q (cadTuplePoint y v)]:=by
  ext i
  induction i using Fin.addCases with
  | left i=>simp [saPolynomialMap,saEval,cadGraphSubstTwo,cadTuplePoint_base]
  | right i=>fin_cases i <;> simp [saPolynomialMap,saEval,cadGraphSubstTwo,cadTuplePoint_suffix]

theorem cadGraphSubstTwo_exact {n k:ℕ}(A:SAExpr (n+2))(p q:MvPolynomial (Fin (n+k)) ℝ)(y:Ambient n)(v:Fin k→ℝ):
    (A.subst (cadGraphSubstTwo p q)).holds (cadTuplePoint y v)↔
      A.holds (cadTuplePoint y ![saEval p (cadTuplePoint y v),saEval q (cadTuplePoint y v)]):=by
  rw [SAExpr.subst_holds,cadGraphSubstTwo_eval]

def cadInverseCandidate {n k:ℕ}(A:SAExpr (n+2))(α β z t:MvPolynomial (Fin (n+k)) ℝ):SAExpr (n+k):=
  .conj (A.subst (cadGraphSubstTwo t z)) (.conj (.gtZero (t-α)) (.gtZero (β-t)))

theorem cadInverseCandidate_exact {n k:ℕ}(A:SAExpr (n+2))(α β z t:MvPolynomial (Fin (n+k)) ℝ)(y:Ambient n)(v:Fin k→ℝ):
    (cadInverseCandidate A α β z t).holds (cadTuplePoint y v)↔
      A.holds (cadTuplePoint y ![saEval t (cadTuplePoint y v),saEval z (cadTuplePoint y v)])∧
        saEval α (cadTuplePoint y v)<saEval t (cadTuplePoint y v)∧saEval t (cadTuplePoint y v)<saEval β (cadTuplePoint y v):=by
  unfold cadInverseCandidate
  simp only [SAExpr.holds,cadGraphSubstTwo_exact]
  change _∧0<saEval (t-α) _∧0<saEval (β-t) _↔_
  simp [saEval,map_sub,sub_pos]

theorem cadInverseCandidate_bound {n k D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    (α β z t:MvPolynomial (Fin (n+k)) ℝ)(hα:α.totalDegree≤1)(hβ:β.totalDegree≤1)(hz:z.totalDegree≤1)(ht:t.totalDegree≤1):
    (cadInverseCandidate A α β z t).size≤D+4∧(cadInverseCandidate A α β z t).degree≤D+4:=by
  unfold cadInverseCandidate
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size,max_le_iff]
  refine ⟨by omega,?_,?_,?_⟩
  · exact (SAExpr.subst_degree _ (cadGraphSubstTwo_degree t z ht hz) A).trans (by omega)
  · exact (MvPolynomial.totalDegree_sub _ _).trans ((max_le ht hα).trans (by omega))
  · exact (MvPolynomial.totalDegree_sub _ _).trans ((max_le hβ ht).trans (by omega))

end
end R604
