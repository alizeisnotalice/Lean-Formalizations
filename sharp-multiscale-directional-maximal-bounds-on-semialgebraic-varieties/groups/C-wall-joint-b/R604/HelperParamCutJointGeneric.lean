module
public import R604.HelperParamCutEndpoints

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000

def paramJointCutOf {m B N s D:ℕ}(C₀:ParamCut m (cadUniformBooleanCutBudget m D) (D^2))
    (C₁:Fin s→ParamCut m B N)(R:ℝ):
    ParamCut m (cadUniformBooleanCutBudget m D+(1+s*(B+1)+B)+1+3+1) (D^2+s*N+2):=
  let C:=(C₀.union (ParamCut.family C₁)).union (ParamCut.endpoints m R)
  C.widen (by simp only [Fintype.card_fin]; exact le_rfl) (by simp only [Fintype.card_fin]; exact le_rfl)

theorem paramJointCutOf_exact {m B N s D:ℕ}(C₀:ParamCut m (cadUniformBooleanCutBudget m D) (D^2))
    (C₁:Fin s→ParamCut m B N)(R:ℝ)(y:Ambient m)(t:ℝ):
    t∈(paramJointCutOf C₀ C₁ R).cuts y↔t∈C₀.cuts y∨(∃i,t∈(C₁ i).cuts y)∨t= -R∨t=R:=by
  unfold paramJointCutOf
  change t∈(C₀.cuts y∪((Finset.univ:Finset (Fin s)).biUnion fun i=>(C₁ i).cuts y))∪({-R,R}:Finset ℝ)↔_
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  tauto

end
end R604
