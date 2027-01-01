module
public import R604.HelperParamScalarAlgebra
public import R604.ActualFixedFormulaAssembly

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def paramVectorExpr {k n:ℕ}(A:Fin n→SAExpr (k+1)):SAExpr (k+n):=
  SAExpr.fixedAll (fun i=> (A i).subst (cadTupleSelect (n:=k) (k:=n) ![i]))

theorem paramVectorExpr_exact {k n:ℕ}(hn:0<n){S:Set (Ambient k)}{f:Fin n→Ambient k→ℝ}
    (A:Fin n→SAExpr (k+1))(hA:∀i,ParamScalarFormula S (f i) (A i))
    (x:Ambient k)(v:Ambient n):
    (paramVectorExpr A).holds (concatAmbient x v)↔x∈S∧v=WithLp.toLp 2 (fun i=>f i x):=by
  have hx:concatAmbient x v=cadTuplePoint x (fun i=>v i):=by
    unfold cadTuplePoint
    congr 1
  rw [hx,paramVectorExpr,SAExpr.fixedAll_exact]
  have H:∀i:Fin n,((A i).subst (cadTupleSelect (n:=k) (k:=n) ![i])).holds
      (cadTuplePoint x (fun i=>v i))↔x∈S∧v i=f i x:=by
    intro i
    rw [cadTupleSelectExpr_exact]
    have h:((fun j:Fin n=>v j)∘(![i]:Fin 1→Fin n))=![v i]:=by funext j;fin_cases j;rfl
    rw [h]
    exact hA i x (v i)
  constructor
  · intro h
    have h0:Fin n:=⟨0,hn⟩
    refine ⟨((H h0).mp (h h0)).1,?_⟩
    ext i
    exact ((H i).mp (h i)).2
  · rintro ⟨hs,rfl⟩ i
    exact (H i).mpr ⟨hs,rfl⟩

theorem paramVectorExpr_bound {k n D:ℕ}(A:Fin n→SAExpr (k+1))
    (hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D):
    (paramVectorExpr A).size≤1+n*(D+1)∧(paramVectorExpr A).degree≤D:=by
  have H:=SAExpr.fixedAll_bound (D:=D) (fun i:Fin n=>(A i).subst (cadTupleSelect (n:=k) (k:=n) ![i])) (by
    intro i
    refine ⟨by simpa only [SAExpr.subst_size] using hAS i,?_⟩
    exact (SAExpr.subst_degree _ (cadTupleSelect_degree ![i]) _).trans (by simpa using hAD i))
  simpa [paramVectorExpr] using H

end
end R604
