module
public import R604.ActualSamplingRootGraphCover

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Fixed sample frequency zero set, including degenerate fibers, with
the actual prescribed semialgebraic joint vector graph. -/
theorem actual_sampling_zero_formula {m n E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤E)(hAD:A.degree≤E)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t)
    (η:Ambient n):
    ∃Z:SAExpr (m+1),Z.size≤(cadMarkerAffineBudgetPoly m n).eval E∧Z.degree≤(cadMarkerAffineBudgetPoly m n).eval E∧
      ∀y:Ambient m,∀t:ℝ,Z.holds (concatAmbient y (scalarPoint t))↔y∈V∧t∈S y∧⟪η,X y t⟫_ℝ=0:=by
  obtain ⟨G,hGS,hGD,hG⟩:=actual_affine_column_graph_quantitative V S X A hAS hAD hA (markerInnerFunctional η) 0
  let E':=(cadExistBlockBudgetPoly (m+2) n).eval (E+2)
  let T:MvPolynomial (Fin (m+1)) ℝ:=MvPolynomial.X (Fin.last m)
  let Z:=G.subst (cadGraphSubstTwo T 0)
  have hT:T.totalDegree≤1:=by simp [T]
  have hZS:Z.size≤E':=by simpa [Z,SAExpr.subst_size] using hGS
  have hZD:Z.degree≤E':=(SAExpr.subst_degree _ (cadGraphSubstTwo_degree T 0 hT (by simp)) G).trans (by simpa using hGD)
  have hZ:∀y:Ambient m,∀t:ℝ,Z.holds (concatAmbient y (scalarPoint t))↔y∈V∧t∈S y∧⟪η,X y t⟫_ℝ=0:=by
    intro y t
    have he:concatAmbient y (scalarPoint t)=cadTuplePoint y ![t]:=by
      unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
    rw [he]
    unfold Z
    rw [cadGraphSubstTwo_exact]
    have hTe:saEval T (cadTuplePoint y ![t])=t:=by
      rw [←he];simp [T,saEval,concatAmbient_last]
    rw [hTe,show saEval (0:MvPolynomial (Fin (m+1)) ℝ) (cadTuplePoint y ![t])=0 by simp [saEval]]
    change cadTuplePoint y ![t,0]∈G.denotation↔_
    rw [hG,parameterizedScalarGraphOn_tuple_exact]
    simp [markerInnerFunctional,eq_comm]
  exact ⟨Z,by simpa [cadMarkerAffineBudgetPoly,E',Polynomial.eval_comp] using hZS,
    by simpa [cadMarkerAffineBudgetPoly,E',Polynomial.eval_comp] using hZD,hZ⟩

end
end R604
