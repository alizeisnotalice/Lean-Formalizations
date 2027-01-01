module
public import R604.HelperParamPivotData

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def ParamPivotData.branchExpr {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool):SAExpr (m+1):=
  .conj (.neg P.cut.expr)
    (.conj (P.Q.expr (.inr (.inl (i,b)))) (SAExpr.fixedAll (fun j:Fin n=>P.Q.expr (.inr (.inr (j,i))))))

def paramBranchBudget (m n D:ℕ):ℕ:=
  paramPivotCutWidth m n D+paramPivotQueryBudget m D+1+n*(paramPivotQueryBudget m D+1)+3

theorem ParamPivotData.branchExpr_bound {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool):
    (P.branchExpr i b).size≤paramBranchBudget m n D∧(P.branchExpr i b).degree≤paramBranchBudget m n D:=by
  have H:=SAExpr.fixedAll_bound (fun j:Fin n=>P.Q.expr (.inr (.inr (j,i))))
    (fun j=>⟨P.Q.size_le _,P.Q.degree_le _⟩)
  simp only [Fintype.card_fin] at H
  have hC:=P.cut.size_le;have hD:=P.cut.degree_le
  have hS:=P.Q.size_le (.inr (.inl (i,b)));have hSD:=P.Q.degree_le (.inr (.inl (i,b)))
  simp only [ParamPivotData.branchExpr,SAExpr.size,SAExpr.degree,paramBranchBudget,max_le_iff]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem ParamPivotData.branchExpr_exact {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool)(y:Ambient m)(t:ℝ):
    (P.branchExpr i b).holds (cadTuplePoint y ![t])↔
      t∉P.cut.cuts y∧t∈paramFiber S y∧0<paramPivotSign b*f i (cadTuplePoint y ![t])∧
      ∀j,|f j (cadTuplePoint y ![t])|≤|f i (cadTuplePoint y ![t])|:=by
  simp only [ParamPivotData.branchExpr,SAExpr.holds,P.cut.exact_at,P.Q.signed,SAExpr.fixedAll_exact,P.Q.compare]
  change (t∉P.cut.cuts y∧(t∈paramFiber S y∧0<paramPivotSign b*f i (cadTuplePoint y ![t]))∧
    (∀j,t∈paramFiber S y∧|f j (cadTuplePoint y ![t])|≤|f i (cadTuplePoint y ![t])|))↔_
  constructor
  · rintro ⟨hn,⟨hs,hp⟩,hc⟩
    exact ⟨hn,hs,hp,fun j=>(hc j).2⟩
  · rintro ⟨hn,hs,hp,hc⟩
    exact ⟨hn,⟨hs,hp⟩,fun j=>⟨hs,hc j⟩⟩

theorem ParamPivotData.branchExpr_const {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool)(y:Ambient m){I:Set ℝ}(hI:OrdConnected I)
    (hNo:∀t∈I,t∉P.cut.cuts y){u v:ℝ}(hu:u∈I)(hv:v∈I):
    (P.branchExpr i b).holds (cadTuplePoint y ![u])↔(P.branchExpr i b).holds (cadTuplePoint y ![v]):=by
  simp only [ParamPivotData.branchExpr,SAExpr.holds,P.cut.exact_at,hNo u hu,hNo v hv,not_false_eq_true,true_and,SAExpr.fixedAll_exact]
  exact and_congr (P.query_const (.inr (.inl (i,b))) y hI hNo hu hv) (forall_congr' fun j=>P.query_const (.inr (.inr (j,i))) y hI hNo hu hv)

theorem paramOpen_interval_of_not_cut (T:Finset ℝ){t:ℝ}(ht:t∉T):
    ∃a c:ℝ,t∈Ioo a c∧∀u∈Ioo a c,u∉T:=by
  have hOpen:IsOpen ((T:Set ℝ)ᶜ):=T.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε,hε,hE⟩:=Metric.isOpen_iff.mp hOpen t ht
  refine ⟨t-ε,t+ε,⟨by linarith,by linarith⟩,?_⟩
  intro u hu
  exact hE (by rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hu.1,hu.2])

theorem ParamPivotData.branch_open {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool)(y:Ambient m):
    IsOpen (paramFiber (P.branchExpr i b).denotation y):=by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have ht':(P.branchExpr i b).holds (cadTuplePoint y ![t]):=ht
  obtain ⟨a,c,hac,hNo⟩:=paramOpen_interval_of_not_cut (P.cut.cuts y) ((P.branchExpr_exact i b y t).mp ht').1
  apply Filter.mem_of_superset (Ioo_mem_nhds hac.1 hac.2)
  intro u hu
  exact (P.branchExpr_const i b y ordConnected_Ioo hNo hac hu).mp ht'

theorem ParamPivotData.branch_subset {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool):
    (P.branchExpr i b).denotation⊆S:=by
  intro x hx
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
  have hv:v=![v 0]:=by funext j;fin_cases j;rfl
  rw [hv] at hx ⊢
  exact ((P.branchExpr_exact i b y (v 0)).mp hx).2.1

end
end R604
