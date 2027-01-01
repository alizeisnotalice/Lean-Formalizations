module
public import R604.HelperParamBranch

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def ParamPivotData.zeroExpr {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f):SAExpr (m+1):=
  .conj (.neg P.cut.expr) (.conj (P.Q.expr (.inl ()))
    (SAExpr.fixedAll (fun i:Fin n×Bool=>.neg (P.Q.expr (.inr (.inl i))))))

def paramZeroBranchBudget (m n D:ℕ):ℕ:=
  paramPivotCutWidth m n D+paramPivotQueryBudget m D+1+Fintype.card (Fin n×Bool)*(paramPivotQueryBudget m D+2)+3

theorem ParamPivotData.zeroExpr_bound {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f):
    P.zeroExpr.size≤paramZeroBranchBudget m n D∧P.zeroExpr.degree≤paramZeroBranchBudget m n D:=by
  have H:=SAExpr.fixedAll_bound (D:=paramPivotQueryBudget m D+1)
    (fun i:Fin n×Bool=>SAExpr.neg (P.Q.expr (.inr (.inl i)))) (by
      intro i
      have hS:=P.Q.size_le (.inr (.inl i))
      have hD:=P.Q.degree_le (.inr (.inl i))
      simp only [SAExpr.size,SAExpr.degree]
      exact ⟨by omega,by omega⟩)
  rw [show paramPivotQueryBudget m D+1+1=paramPivotQueryBudget m D+2 by omega] at H
  have hS:=P.Q.size_le (.inl ());have hD:=P.Q.degree_le (.inl ())
  have hCS:=P.cut.size_le;have hCD:=P.cut.degree_le
  simp only [ParamPivotData.zeroExpr,SAExpr.size,SAExpr.degree,paramZeroBranchBudget,max_le_iff]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem ParamPivotData.zeroExpr_exact {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m)(t:ℝ):
    P.zeroExpr.holds (cadTuplePoint y ![t])↔
      t∉P.cut.cuts y∧t∈paramFiber S y∧∀j,f j (cadTuplePoint y ![t])=0:=by
  simp only [ParamPivotData.zeroExpr,SAExpr.holds,P.cut.exact_at,P.Q.domain,SAExpr.fixedAll_exact,P.Q.signed]
  change (t∉P.cut.cuts y∧t∈paramFiber S y∧(∀i:Fin n×Bool,¬(t∈paramFiber S y∧0<paramPivotSign i.2*f i.1 (cadTuplePoint y ![t]))))↔_
  constructor
  · rintro ⟨hn,hs,hSign⟩
    refine ⟨hn,hs,fun j=>?_⟩
    have hP:¬0<f j (cadTuplePoint y ![t]):=by
      intro h
      apply hSign (j,true)
      exact ⟨hs,by simpa [paramPivotSign] using h⟩
    have hN:¬f j (cadTuplePoint y ![t])<0:=by
      intro h
      apply hSign (j,false)
      exact ⟨hs,by simp [paramPivotSign,h]⟩
    linarith
  · rintro ⟨hn,hs,hz⟩
    refine ⟨hn,hs,fun i hi=>?_⟩
    have H:=hi.2
    rw [hz i.1,mul_zero] at H
    exact (lt_irrefl _ H)

theorem ParamPivotData.zeroExpr_const {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m){I:Set ℝ}(hI:OrdConnected I)
    (hNo:∀t∈I,t∉P.cut.cuts y){u v:ℝ}(hu:u∈I)(hv:v∈I):
    P.zeroExpr.holds (cadTuplePoint y ![u])↔P.zeroExpr.holds (cadTuplePoint y ![v]):=by
  simp only [ParamPivotData.zeroExpr,SAExpr.holds,P.cut.exact_at,hNo u hu,hNo v hv,not_false_eq_true,true_and,SAExpr.fixedAll_exact]
  exact and_congr (P.query_const (.inl ()) y hI hNo hu hv)
    (forall_congr' fun i=>not_congr (P.query_const (.inr (.inl i)) y hI hNo hu hv))

theorem ParamPivotData.zeroExpr_open {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m):IsOpen (paramFiber P.zeroExpr.denotation y):=by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have ht':P.zeroExpr.holds (cadTuplePoint y ![t]):=ht
  obtain ⟨a,c,hac,hNo⟩:=paramOpen_interval_of_not_cut (P.cut.cuts y) ((P.zeroExpr_exact y t).mp ht').1
  apply Filter.mem_of_superset (Ioo_mem_nhds hac.1 hac.2)
  intro u hu
  exact (P.zeroExpr_const y ordConnected_Ioo hNo hac hu).mp ht'

theorem ParamPivotData.zeroExpr_subset {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f):P.zeroExpr.denotation⊆S:=by
  intro x hx
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
  have hv:v=![v 0]:=by funext j;fin_cases j;rfl
  rw [hv] at hx ⊢
  exact ((P.zeroExpr_exact y (v 0)).mp hx).2.1

/-- Coverage of all non-cut points by explicitly semialgebraic branches,
including the zero branch. No point outside the removed cut is dropped. -/
theorem ParamPivotData.branch_cover {m n D:ℕ}(hn:0<n){S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m)(t:ℝ)(ht:t∈paramFiber S y)(hNo:t∉P.cut.cuts y):
    P.zeroExpr.holds (cadTuplePoint y ![t])∨∃i b,(P.branchExpr i b).holds (cadTuplePoint y ![t]):=by
  obtain ⟨a,c,hac,hCut⟩:=paramOpen_interval_of_not_cut (P.cut.cuts y) hNo
  have hI:Ioo a c⊆paramFiber S y:=fun u hu=>(P.domain_const y ordConnected_Ioo hCut hac hu).mp ht
  rcases P.pivot_on_interval hn y (hac.1.trans hac.2) hI hCut with H|⟨i,b,H⟩
  · exact Or.inl ((P.zeroExpr_exact y t).mpr ⟨hNo,ht,H t hac⟩)
  · exact Or.inr ⟨i,b,(P.branchExpr_exact i b y t).mpr ⟨hNo,ht,H t hac⟩⟩

end
end R604
