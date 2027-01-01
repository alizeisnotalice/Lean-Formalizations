module
public import R604.HelperParamScalarAlgebra
public import R604.ActualQuantitativeFiniteFiberGraphs

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def paramEndpointIntervalRaw {m:ℕ}(A B:SAExpr (m+1)):SAExpr ((m+1)+2):=
  .conj (A.subst (cadTupleSelect (n:=m) (k:=3) ![1]))
    (.conj (B.subst (cadTupleSelect (n:=m) (k:=3) ![2]))
      (.conj (.gtZero (cadTupleVar (n:=m) (k:=3) 0-cadTupleVar 1))
        (.gtZero (cadTupleVar (n:=m) (k:=3) 2-cadTupleVar 0))))

theorem paramEndpointIntervalRaw_exact {m:ℕ}(A B:SAExpr (m+1))(y:Ambient m)(t a c:ℝ):
    (paramEndpointIntervalRaw A B).holds (cadTuplePoint y ![t,a,c])↔
      A.holds (cadTuplePoint y ![a])∧B.holds (cadTuplePoint y ![c])∧a<t∧t<c:=by
  simp only [paramEndpointIntervalRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![t,a,c]:Fin 3→ℝ)∘(![1]:Fin 1→Fin 3)=![a]:=by funext i;fin_cases i;rfl
  have h2:(![t,a,c]:Fin 3→ℝ)∘(![2]:Fin 1→Fin 3)=![c]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  simp [saEval,cadTupleVar,cadTuplePoint_suffix,sub_pos]

theorem paramEndpointIntervalRaw_bound {m D:ℕ}(A B:SAExpr (m+1))
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    (paramEndpointIntervalRaw A B).size≤2*D+5∧(paramEndpointIntervalRaw A B).degree≤2*D+5:=by
  have h1:(A.subst (cadTupleSelect (n:=m) (k:=3) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hAD)
  have h2:(B.subst (cadTupleSelect (n:=m) (k:=3) ![2])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![2]) _).trans (by simpa using hBD)
  have h3:(cadTupleVar (n:=m) (k:=3) 0-cadTupleVar 1).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
  have h4:(cadTupleVar (n:=m) (k:=3) 2-cadTupleVar 0).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
  unfold paramEndpointIntervalRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (max_le (h3.trans (by omega)) (h4.trans (by omega))))⟩

def paramEndpointIntervalBudget (m D:ℕ):ℕ:=cadExistBlockBudget (m+1) 2 (2*D+5)

/-- Exact vertical open intervals between two globally single-valued
semialgebraic endpoint graphs, without any assumptions on other fibers. -/
theorem actual_param_endpoint_interval {m D:ℕ}(A B:SAExpr (m+1))
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    ∃C:SAExpr (m+1),C.size≤paramEndpointIntervalBudget m D∧C.degree≤paramEndpointIntervalBudget m D∧
      ∀y t,C.holds (cadTuplePoint y ![t])↔
        ∃a c,A.holds (cadTuplePoint y ![a])∧B.holds (cadTuplePoint y ![c])∧a<t∧t<c:=by
  have h:=paramEndpointIntervalRaw_bound A B hAS hAD hBS hBD
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential (paramEndpointIntervalRaw A B) h.1 h.2
  refine ⟨C,hCS,hCD,fun y t=>?_⟩
  rw [hC]
  simp_rw [paramTuple_ratio_concat,paramEndpointIntervalRaw_exact]
  exact ⟨fun ⟨z,hz⟩=>⟨z 0,z 1,hz⟩,fun ⟨a,c,h⟩=>⟨WithLp.toLp 2 ![a,c],h⟩⟩

end
end R604
