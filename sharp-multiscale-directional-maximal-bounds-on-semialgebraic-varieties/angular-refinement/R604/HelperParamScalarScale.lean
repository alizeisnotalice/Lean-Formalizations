module
public import R604.HelperParamScalarRestriction

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def paramScalarScaleRaw {k:ℕ}(A:SAExpr (k+1))(σ:ℝ):SAExpr (k+2):=
  .conj (A.subst (cadTupleSelect (n:=k) (k:=2) ![1]))
    (.eqZero (cadTupleVar (n:=k) (k:=2) 0-MvPolynomial.C σ*cadTupleVar 1))

theorem paramScalarScaleRaw_exact {k:ℕ}(A:SAExpr (k+1))(σ:ℝ)(x:Ambient k)(z u:ℝ):
    (paramScalarScaleRaw A σ).holds (cadTuplePoint x ![z,u])↔A.holds (cadTuplePoint x ![u])∧z=σ*u:=by
  simp only [paramScalarScaleRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have he:(![z,u]:Fin 2→ℝ)∘(![1]:Fin 1→Fin 2)=![u]:=by funext i;fin_cases i;rfl
  rw [he]
  have H:saEval (cadTupleVar (n:=k) (k:=2) 0-MvPolynomial.C σ*cadTupleVar 1) (cadTuplePoint x ![z,u])=z-σ*u:=by
    simp [saEval,cadTupleVar,cadTuplePoint_suffix]
  change _∧saEval (cadTupleVar (n:=k) (k:=2) 0-MvPolynomial.C σ*cadTupleVar 1) (cadTuplePoint x ![z,u])=0↔_
  rw [H,sub_eq_zero]

theorem actual_param_scalar_scale_formula {k D:ℕ}{S:Set (Ambient k)}{f:Ambient k→ℝ}
    (A:SAExpr (k+1))(σ:ℝ)(hS:A.size≤D)(hD:A.degree≤D)(hA:ParamScalarFormula S f A):
    ∃B:SAExpr (k+1),B.size≤cadQEBudget (k+1) (D+2)∧B.degree≤cadQEBudget (k+1) (D+2)∧
      ParamScalarFormula S (fun x=>σ*f x) B:=by
  let C:=paramScalarScaleRaw A σ
  have hCS:C.size≤D+2:=by unfold C paramScalarScaleRaw;simp only [SAExpr.size,SAExpr.subst_size];omega
  have hCD:C.degree≤D+2:=by
    unfold C paramScalarScaleRaw
    simp only [SAExpr.degree]
    apply max_le
    · exact (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hD.trans (show D≤D+2 by omega))
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((cadTupleVar_degree _).trans (by omega))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [cadTupleVar])))
  let B:=cadExistsFormula C hCS hCD
  have hB:=cadExistsFormula_bound C hCS hCD
  refine ⟨B,hB.1,hB.2,fun x z=>?_⟩
  unfold B
  rw [cadExistsFormula_exact]
  have he:∀u:ℝ,concatAmbient (cadTuplePoint x ![z]) (scalarPoint u)=cadTuplePoint x ![z,u]:=by
    intro u
    rw [cadTuplePoint_append]
    congr 1;funext i;fin_cases i <;> rfl
  simp_rw [he,C,paramScalarScaleRaw_exact,show ∀u,A.holds (cadTuplePoint x ![u])↔x∈S∧u=f x from hA x]
  constructor
  · rintro ⟨u,⟨hx,hu⟩,hz⟩
    exact ⟨hx,hu ▸ hz⟩
  · rintro ⟨hx,hz⟩
    exact ⟨f x,⟨hx,rfl⟩,hz⟩

end
end R604
