module
public import R604.HelperParamScalarAlgebra

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
def paramScalarAbsLeRaw {k:ℕ}(A B:SAExpr (k+1)):SAExpr (k+2):=
  .conj (A.subst (cadTupleSelect (n:=k) (k:=2) ![0]))
    (.conj (B.subst (cadTupleSelect (n:=k) (k:=2) ![1]))
      (.neg (.gtZero (cadTupleVar (n:=k) (k:=2) 0^2-cadTupleVar 1^2))))

theorem paramScalarAbsLeRaw_exact {k:ℕ}(A B:SAExpr (k+1))(x:Ambient k)(u v:ℝ):
    (paramScalarAbsLeRaw A B).holds (cadTuplePoint x ![u,v])↔
      A.holds (cadTuplePoint x ![u])∧B.holds (cadTuplePoint x ![v])∧|u|≤|v|:=by
  simp only [paramScalarAbsLeRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![u,v]:Fin 2→ℝ)∘(![0]:Fin 1→Fin 2)=![u]:=by funext i;fin_cases i;rfl
  have h2:(![u,v]:Fin 2→ℝ)∘(![1]:Fin 1→Fin 2)=![v]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  have H:saEval (cadTupleVar (n:=k) (k:=2) 0^2-cadTupleVar 1^2)
      (cadTuplePoint x ![u,v])=u^2-v^2:=by
    simp [saEval,cadTupleVar,cadTuplePoint_suffix]
  change _∧_∧¬ 0<saEval (cadTupleVar (n:=k) (k:=2) 0^2-cadTupleVar 1^2) (cadTuplePoint x ![u,v]) ↔ _
  rw [H,not_lt,sub_nonpos,←sq_abs u,←sq_abs v,sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]

theorem paramScalarAbsLeRaw_bound {k D:ℕ}(A B:SAExpr (k+1))
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    (paramScalarAbsLeRaw A B).size≤2*D+4∧(paramScalarAbsLeRaw A B).degree≤2*D+4:=by
  have h1:(A.subst (cadTupleSelect (n:=k) (k:=2) ![0])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![0]) _).trans (by simpa using hAD)
  have h2:(B.subst (cadTupleSelect (n:=k) (k:=2) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hBD)
  have h3:(cadTupleVar (n:=k) (k:=2) 0^2-cadTupleVar 1^2).totalDegree≤2:=by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [cadTupleVar])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [cadTupleVar])
  unfold paramScalarAbsLeRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.trans (by omega)))⟩

/-- The actual greatest-component selection predicates are univariate
Boolean formulas, before any of the observed labels are selected. -/
theorem actual_param_scalar_abs_le_formula {k D:ℕ}{S:Set (Ambient k)}{f g:Ambient k→ℝ}
    (A B:SAExpr (k+1))(hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D)
    (hA:ParamScalarFormula S f A)(hB:ParamScalarFormula S g B):
    ∃C:SAExpr k,C.size≤cadExistBlockBudget k 2 (2*D+4)∧C.degree≤cadExistBlockBudget k 2 (2*D+4)∧
      ∀x,C.holds x↔x∈S∧|f x|≤|g x|:=by
  have hBound:=paramScalarAbsLeRaw_bound A B hAS hAD hBS hBD
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential (n:=k) (m:=2) (paramScalarAbsLeRaw A B) hBound.1 hBound.2
  refine ⟨C,hCS,hCD,fun x=>?_⟩
  rw [hC]
  simp_rw [paramTuple_pair_concat,paramScalarAbsLeRaw_exact,show ∀u,A.holds (cadTuplePoint x ![u])↔x∈S∧u=f x from hA x,show ∀v,B.holds (cadTuplePoint x ![v])↔x∈S∧v=g x from hB x]
  constructor
  · rintro ⟨z,⟨hx,hu⟩,⟨_,hv⟩,he⟩
    exact ⟨hx,by simpa [hu,hv] using he⟩
  · rintro ⟨hx,hLe⟩
    exact ⟨scalarGraphPoint (f x) (g x),⟨hx,rfl⟩,⟨hx,rfl⟩,hLe⟩

end
end R604
