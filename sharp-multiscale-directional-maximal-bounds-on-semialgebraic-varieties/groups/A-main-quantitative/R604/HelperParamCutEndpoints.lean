module
public import R604.HelperParamCut

@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000

def ParamCut.endpoints (m:ℕ)(R:ℝ):ParamCut m 3 2 where
  expr:=.disj (.eqZero (cadTupleVar (n:=m) (k:=1) 0-MvPolynomial.C (-R)))
    (.eqZero (cadTupleVar (n:=m) (k:=1) 0-MvPolynomial.C R))
  cuts:=fun _=>{-R,R}
  size_le:=by simp [SAExpr.size]
  degree_le:=by
    simp only [SAExpr.degree,max_le_iff]
    constructor <;> apply (MvPolynomial.totalDegree_sub _ _).trans <;>
      exact max_le ((cadTupleVar_degree _).trans (by decide)) (by simp)
  card_le:=fun _=>by exact (Finset.card_insert_le _ _).trans (by simp)
  exact_at:=by
    intro y t
    simp [SAExpr.holds,saEval,cadTupleVar,cadTuplePoint_suffix,sub_eq_zero]
    have h:t+R=0↔t= -R:=by constructor <;> intro H <;> linarith
    rw [h]

theorem paramCut_adjacent_interval (F:Finset ℝ){t a₀ c₀:ℝ}(ha:a₀∈F)(hc:c₀∈F)
    (hat:a₀<t)(htc:t<c₀)(ht:t∉F):
    ∃a∈F,∃c∈F,t∈Ioo a c∧∀u∈Ioo a c,u∉F:=by
  let A:=F.filter (fun u=>u<t)
  let C:=F.filter (fun u=>t<u)
  have hA:A.Nonempty:=⟨a₀,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
  have hC:C.Nonempty:=⟨c₀,Finset.mem_filter.mpr ⟨hc,htc⟩⟩
  let a:=A.max' hA
  let c:=C.min' hC
  have ham:=Finset.mem_filter.mp (A.max'_mem hA)
  have hcm:=Finset.mem_filter.mp (C.min'_mem hC)
  refine ⟨a,ham.1,c,hcm.1,⟨ham.2,hcm.2⟩,?_⟩
  intro u hu hU
  rcases lt_trichotomy u t with hlt|rfl|hgt
  · exact (not_le_of_gt hu.1) (Finset.le_max' A u (Finset.mem_filter.mpr ⟨hU,hlt⟩))
  · exact ht hU
  · exact (not_le_of_gt hu.2) (Finset.min'_le C u (Finset.mem_filter.mpr ⟨hU,hgt⟩))

end
end R604
