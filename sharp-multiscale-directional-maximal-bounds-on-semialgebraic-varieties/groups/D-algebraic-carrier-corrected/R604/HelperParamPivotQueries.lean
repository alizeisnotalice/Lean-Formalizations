module
public import R604.HelperParamCut
public import R604.ActualFixedFormulaAssembly

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def paramPivotSign (b:Bool):ℝ:=if b then 1 else -1

theorem paramPivotSign_abs (b:Bool):|paramPivotSign b|=1:=by cases b <;> norm_num [paramPivotSign]

abbrev ParamPivotIndex (n:ℕ):=Unit⊕((Fin n×Bool)⊕(Fin n×Fin n))

def paramPivotQueryBudget (m D:ℕ):ℕ:=
  cadQEBudget (m+1) D+cadQEBudget (m+1) (D+2)+cadExistBlockBudget (m+1) 2 (2*D+4)

def paramPivotQueryWidth (m n D:ℕ):ℕ:=
  let B:=cadUniformBooleanCutBudget m (paramPivotQueryBudget m D)
  1+Fintype.card (ParamPivotIndex n)*(B+1)+B

def paramPivotQueryCount (m n D:ℕ):ℕ:=Fintype.card (ParamPivotIndex n)*(paramPivotQueryBudget m D)^2

structure ParamPivotQueries (m n D:ℕ)(S:Set (Ambient (m+1)))(f:Fin n→Ambient (m+1)→ℝ) where
  expr:ParamPivotIndex n→SAExpr (m+1)
  size_le:∀i,(expr i).size≤paramPivotQueryBudget m D
  degree_le:∀i,(expr i).degree≤paramPivotQueryBudget m D
  domain:∀x,(expr (.inl ())).holds x↔x∈S
  signed:∀i b x,(expr (.inr (.inl (i,b)))).holds x↔x∈S∧0<paramPivotSign b*f i x
  compare:∀i j x,(expr (.inr (.inr (i,j)))).holds x↔x∈S∧|f i x|≤|f j x|

theorem actual_param_pivot_queries {m n D:ℕ}(hn:0<n){S:Set (Ambient (m+1))}(f:Fin n→Ambient (m+1)→ℝ)
    (A:Fin n→SAExpr (m+2))(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,ParamScalarFormula S (f i) (A i)):
    Nonempty (ParamPivotQueries m n D S f):=by
  let i₀:Fin n:=⟨0,hn⟩
  let B:=paramScalarDomainFormula (A i₀) (hAS i₀) (hAD i₀)
  have hB:=cadExistsFormula_bound (A i₀) (hAS i₀) (hAD i₀)
  choose P hPS hPD hP using fun i:Fin n×Bool=>
    actual_param_scalar_signed_formula (A i.1) (paramPivotSign i.2) (hAS i.1) (hAD i.1) (hA i.1)
  choose Q hQS hQD hQ using fun i:Fin n×Fin n=>
    actual_param_scalar_abs_le_formula (A i.1) (A i.2) (hAS i.1) (hAD i.1) (hAS i.2) (hAD i.2) (hA i.1) (hA i.2)
  let E:ParamPivotIndex n→SAExpr (m+1):=Sum.elim (fun _=>B) (Sum.elim P Q)
  refine ⟨⟨E,?_,?_,?_,?_,?_⟩⟩
  · rintro (_|i|i)
    · exact hB.1.trans (by unfold paramPivotQueryBudget;omega)
    · exact (hPS i).trans (by unfold paramPivotQueryBudget;omega)
    · exact (hQS i).trans (by unfold paramPivotQueryBudget;omega)
  · rintro (_|i|i)
    · exact hB.2.trans (by unfold paramPivotQueryBudget;omega)
    · exact (hPD i).trans (by unfold paramPivotQueryBudget;omega)
    · exact (hQD i).trans (by unfold paramPivotQueryBudget;omega)
  · exact paramScalarDomainFormula_exact (A i₀) (hAS i₀) (hAD i₀) (hA i₀)
  · exact fun i b=>hP (i,b)
  · exact fun i j=>hQ (i,j)

theorem paramPivotIndex_card (n:ℕ):Fintype.card (ParamPivotIndex n)=1+2*n+n*n:=by
  simp [ParamPivotIndex,Fintype.card_sum,Fintype.card_prod];ring

def ParamPivotQueries.cut {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotQueries m n D S f):ParamCut m (paramPivotQueryWidth m n D) (paramPivotQueryCount m n D):=by
  exact ParamCut.family (fun i:ParamPivotIndex n=>ParamCut.boolean (Q.expr i) (Q.size_le i) (Q.degree_le i))

theorem ParamPivotQueries.cut_contains {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotQueries m n D S f)(i:ParamPivotIndex n)(y:Ambient m):
    cadUniformBooleanCut (Q.expr i) y⊆Q.cut.cuts y:=by
  intro t ht
  change t∈(Finset.univ:Finset (ParamPivotIndex n)).biUnion (fun i=>cadUniformBooleanCut (Q.expr i) y)
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩
end
end R604
