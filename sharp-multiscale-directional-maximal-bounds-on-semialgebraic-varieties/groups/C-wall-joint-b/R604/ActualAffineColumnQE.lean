module
public import R604.ActualAffineColumnGraph

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact graph of every affine functional of a jointly semialgebraic
vector column, with polynomial complexity uniform in the affine coefficients. -/
theorem actual_affine_column_graph_quantitative {m n D:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤D)(hAD:A.degree≤D)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t)
    (ell:Ambient n→ₗ[ℝ] ℝ)(q:ℝ):
    SemialgebraicComplexity ((cadExistBlockBudgetPoly (m+2) n).eval (D+2))
      (parameterizedScalarGraphOn V S (fun y t=>ell (X y t)+q)):=by
  let B:SAExpr ((m+2)+n):=.conj (A.subst (cadAffineColumnProject m n)) (.eqZero (cadAffineColumnEquation m n ell q))
  have hBS:B.size≤D+2:=by
    unfold B
    simp only [SAExpr.size,SAExpr.subst_size]
    omega
  have hBD:B.degree≤D+2:=by
    unfold B
    simp only [SAExpr.degree,max_le_iff]
    refine ⟨?_,(cadAffineColumnEquation_degree _ _ _ _).trans (by omega)⟩
    have H:=SAExpr.subst_degree (cadAffineColumnProject m n) (cadAffineColumnProject_degree m n) A
    simp only [Nat.mul_one] at H
    exact H.trans (by omega)
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential B hBS hBD
  rw [cadExistBlockBudgetPoly_eval]
  refine ⟨C,hCS,hCD,?_⟩
  ext x
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=2) x
  have hV:v=![v 0,v 1]:=by ext i;fin_cases i <;> rfl
  rw [hV]
  change C.holds _↔_
  rw [hC,parameterizedScalarGraphOn_tuple_exact]
  have H:∀w:Ambient n,B.holds (concatAmbient (cadTuplePoint y ![v 0,v 1]) w)↔
      y∈V∧v 0∈S y∧w=X y (v 0)∧v 1=ell w+q:=by
    intro w
    unfold B
    simp only [SAExpr.holds]
    change (A.subst (cadAffineColumnProject m n)).holds _∧saEval (cadAffineColumnEquation m n ell q) _=0↔_
    rw [SAExpr.subst_holds,cadAffineColumnProject_eval,hA,cadAffineColumnEquation_eval,sub_eq_zero]
    tauto
  simp_rw [H]
  constructor
  · rintro ⟨w,hy,ht,rfl,hz⟩
    exact ⟨hy,ht,hz⟩
  · rintro ⟨hy,ht,hz⟩
    exact ⟨X y (v 0),hy,ht,rfl,hz⟩

end
end R604
