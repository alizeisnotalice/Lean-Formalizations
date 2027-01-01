module
public import R604.HelperParamFiberDerivative
public import R604.ActualUniformLogCutFormula

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- One uniform semialgebraic finite vertical cut relation. Both the
fiber count and the genuine Boolean description are controlled. -/
structure ParamCut (m B N:ℕ) where
  expr:SAExpr (m+1)
  cuts:Ambient m→Finset ℝ
  size_le:expr.size≤B
  degree_le:expr.degree≤B
  card_le:∀y,(cuts y).card≤N
  exact_at:∀y t,expr.holds (cadTuplePoint y ![t])↔t∈cuts y

def ParamCut.boolean {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D):
    ParamCut m (cadUniformBooleanCutBudget m D) (D^2) where
  expr:=cadUniformBooleanCutFormula A hD
  cuts:=cadUniformBooleanCut A
  size_le:=(cadUniformBooleanCutFormula_bound A hS hD).1
  degree_le:=(cadUniformBooleanCutFormula_bound A hS hD).2
  card_le:=cadUniformBooleanCut_card A hS hD
  exact_at:=fun y t=>by rw [paramTuple_one];exact cadUniformBooleanCutFormula_exact A hD y t

def ParamCut.log {m D:ℕ}(A:SAExpr (m+2))(hS:A.size≤D)(hD:A.degree≤D):
    ParamCut m (cadUniformLogCutFormulaBudget m D) (cadUniformLogCutCardBudget m D) where
  expr:=cadUniformLogCutFormula A hS hD
  cuts:=cadUniformLogCut A hS hD
  size_le:=(cadUniformLogCutFormula_bound A hS hD).1
  degree_le:=(cadUniformLogCutFormula_bound A hS hD).2
  card_le:=cadUniformLogCut_card A hS hD
  exact_at:=fun y t=>by rw [paramTuple_one];exact cadUniformLogCutFormula_exact A hS hD y t

def ParamCut.widen {m B N B' N':ℕ}(C:ParamCut m B N)(hB:B≤B')(hN:N≤N'):ParamCut m B' N' where
  expr:=C.expr
  cuts:=C.cuts
  size_le:=C.size_le.trans hB
  degree_le:=C.degree_le.trans hB
  card_le:=fun y=>(C.card_le y).trans hN
  exact_at:=C.exact_at

def ParamCut.union {m B C N M:ℕ}(P:ParamCut m B N)(Q:ParamCut m C M):ParamCut m (B+C+1) (N+M) where
  expr:=.disj P.expr Q.expr
  cuts:=fun y=>P.cuts y∪Q.cuts y
  size_le:=by simp only [SAExpr.size];have hP:=P.size_le;have hQ:=Q.size_le;omega
  degree_le:=by
    simp only [SAExpr.degree]
    exact max_le (P.degree_le.trans (by omega)) (Q.degree_le.trans (by omega))
  card_le:=fun y=>(Finset.card_union_le _ _).trans (Nat.add_le_add (P.card_le y) (Q.card_le y))
  exact_at:=fun y t=>by simp only [SAExpr.holds,Finset.mem_union,P.exact_at,Q.exact_at]

def ParamCut.family {m B N:ℕ}{ι:Type*}[Fintype ι](P:ι→ParamCut m B N):
    ParamCut m (1+Fintype.card ι*(B+1)+B) (Fintype.card ι*N) where
  expr:=SAExpr.orList (((Finset.univ:Finset ι).toList).map fun i=>(P i).expr)
  cuts:=fun y=>(Finset.univ:Finset ι).biUnion fun i=>(P i).cuts y
  size_le:=by
    have H:=SAExpr.orList_bound (((Finset.univ:Finset ι).toList).map fun i=>(P i).expr) (S:=B) (D:=B) (by
      intro b hb
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
      exact ⟨(P i).size_le,(P i).degree_le⟩)
    simp only [List.length_map,Finset.length_toList,Finset.card_univ] at H
    exact H.1.trans (by omega)
  degree_le:=by
    have H:=SAExpr.orList_bound (((Finset.univ:Finset ι).toList).map fun i=>(P i).expr) (S:=B) (D:=B) (by
      intro b hb
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
      exact ⟨(P i).size_le,(P i).degree_le⟩)
    exact H.2.trans (by omega)
  card_le:=by
    intro y
    apply Finset.card_biUnion_le.trans
    calc _≤∑i:ι,N:=Finset.sum_le_sum fun i _=>(P i).card_le y
         _=_:=by simp
  exact_at:=by
    intro y t
    simp only [SAExpr.orList_exact,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_and_eq_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,h⟩;exact ⟨i,(P i).exact_at y t |>.mp h⟩
    · rintro ⟨i,hi⟩;exact ⟨(P i).expr,⟨i,rfl⟩,((P i).exact_at y t).mpr hi⟩

def ParamCut.remove {m B N:ℕ}(P:ParamCut m B N)(S:Set (Ambient (m+1))):Set (Ambient (m+1)):=
  S∩P.expr.denotationᶜ

theorem ParamCut.remove_fiber {m B N:ℕ}(P:ParamCut m B N)(S:Set (Ambient (m+1)))(y:Ambient m):
    paramFiber (P.remove S) y=paramFiber S y\(P.cuts y:Set ℝ):=by
  ext t
  change (cadTuplePoint y ![t]∈S∧¬P.expr.holds (cadTuplePoint y ![t]))↔_
  rw [P.exact_at]
  rfl

theorem ParamCut.remove_open {m B N:ℕ}(P:ParamCut m B N)(S:Set (Ambient (m+1)))
    (hOpen:∀y,IsOpen (paramFiber S y)):∀y,IsOpen (paramFiber (P.remove S) y):=by
  intro y
  rw [P.remove_fiber]
  exact (hOpen y).sdiff (P.cuts y).finite_toSet.isClosed

theorem ParamCut.log_prepared {m D:ℕ}{S:Set (Ambient (m+1))}{f:Ambient (m+1)→ℝ}
    (A:SAExpr (m+2))(hS:A.size≤D)(hD:A.degree≤D)(hA:ParamScalarFormula S f A)
    (y:Ambient m){a c:ℝ}(hac:a<c)(hI:Ioo a c⊆paramFiber S y)
    (hNo:∀t∈Ioo a c,t∉(ParamCut.log A hS hD).cuts y):
    ScalarLogderPrepared (paramFiberFun f y) (Ioo a c) (markerDistance a c) (D+1):=
  cadUniformLogPrepared_scalar A hS hD (paramScalarFormula_fiber hA) y (mem_univ _) hac hI hNo

end
end R604
