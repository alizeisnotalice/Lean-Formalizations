module
public import R604.HelperParamInitialTreeStep
public import R604.HelperParamGroupCoordinates
public import R604.HelperParamCutJointGeneric

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def paramJointTreeDegree (m n s D:ℕ):ℕ:=paramInitialTreeDegree m n (paramGroupCoordinateBudget m n s D)
def paramJointTreeWidth (m n s D:ℕ):ℕ:=
  let B:=paramInitialTreeWidth m n (paramGroupCoordinateBudget m n s D)
  cadUniformBooleanCutBudget m D+(1+s*(B+1)+B)+1+3+1
def paramJointTreeCount (m n s D:ℕ):ℕ:=D^2+s*paramInitialTreeCount m n (paramGroupCoordinateBudget m n s D)+2
def paramJointTreeWeight (m n s D:ℕ):ℝ:=paramInitialTreeWeight m n (paramGroupCoordinateBudget m n s D)

structure ParamJointTree (m n s D:ℕ)(S:Set (Ambient (m+1)))(V:Ambient (m+1)→Fin s→Ambient n)(R:ℝ) where
  cut:ParamCut m (paramJointTreeWidth m n s D) (paramJointTreeCount m n s D)
  left_cut:∀y,-R∈cut.cuts y
  right_cut:∀y,R∈cut.cuts y
  leaves:Fin s→List (ParamChainTerminal m n (paramJointTreeDegree m n s D))
  length_le:∀i,(leaves i).length≤paramInitialTreeLeafCount n
  subset:∀i,∀T∈leaves i,T.P.S⊆S
  scale:∀i,∀T∈leaves i,∀y t,t∈paramFiber T.P.S y→∃c:ℝ,
    V (cadTuplePoint y ![t]) i=c • T.P.vector 0 y t
  weight_le:∀i,∀T∈leaves i,T.P.K≤paramJointTreeWeight m n s D
  cover:∀y a c t,t∈Ioo a c→t∈paramFiber S y→(∀u∈Ioo a c,u∉cut.cuts y)→
    ∀i,∃T∈leaves i,Ioo a c⊆paramFiber T.P.S y

theorem actual_param_joint_tree_from_family {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (R:ℝ)(B:SAExpr (m+1))(hBS:B.size≤D)(hBD:B.degree≤D)(hB:B.denotation=S)
    (T:∀i:Fin s,ParamInitialTree m n (paramGroupCoordinateBudget m n s D) S (fun j x=>V x i j)):
    Nonempty (ParamJointTree m n s D S V R):=by
  let C₀:=ParamCut.boolean (D:=D) B hBS hBD
  let C:ParamCut m (paramJointTreeWidth m n s D) (paramJointTreeCount m n s D):=
    paramJointCutOf (m:=m) (B:=paramInitialTreeWidth m n (paramGroupCoordinateBudget m n s D))
      (N:=paramInitialTreeCount m n (paramGroupCoordinateBudget m n s D)) (s:=s) (D:=D) C₀ (fun i=>(T i).cut) R
  have hC:∀y t,t∈C.cuts y↔t∈C₀.cuts y∨(∃i:Fin s,t∈(T i).cut.cuts y)∨t= -R∨t=R:=
    paramJointCutOf_exact C₀ (fun i=>(T i).cut) R
  refine ⟨⟨C,?_,?_,fun i=>(T i).leaves,fun i=>(T i).length_le,fun i=>(T i).subset,?_,fun i=>(T i).weight_le,?_⟩⟩
  · intro y
    exact (hC y (-R)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · intro y
    exact (hC y R).mpr (Or.inr (Or.inr (Or.inr rfl)))
  · intro i U hU y t ht
    obtain ⟨c,hc⟩:=(T i).scale U hU y t ht
    refine ⟨c,?_⟩
    have he:curveCoordVector (fun j=>paramFiberFun (fun x=>V x i j) y) t=V (cadTuplePoint y ![t]) i:=by ext j;rfl
    rw [he] at hc
    exact hc
  · intro y a c t ht hts hNo i
    have hN₀:∀u∈Ioo a c,u∉C₀.cuts y:=by
      intro u hu hh
      exact hNo u hu ((hC y u).mpr (Or.inl hh))
    have hN₁:∀u∈Ioo a c,u∉(T i).cut.cuts y:=by
      intro u hu hh
      exact hNo u hu ((hC y u).mpr (Or.inr (Or.inl ⟨i,hh⟩)))
    have hI:Ioo a c⊆paramFiber S y:=by
      intro u hu
      have H:=cadUniformBooleanCut_constancy B y ordConnected_Ioo hN₀ ht hu
      rw [←paramTuple_one,←paramTuple_one] at H
      change cadTuplePoint y ![u]∈S
      rw [←hB]
      exact H.mp (by change cadTuplePoint y ![t]∈S at hts;rw [←hB] at hts;exact hts)
    exact (T i).cover y a c (ht.1.trans ht.2) hI hN₁


theorem actual_param_joint_tree {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (hn:0<n)(h:GroupCarrier D (m+1) S V)(R:ℝ):Nonempty (ParamJointTree m n s D S V R):=by
  obtain ⟨B,hBS,hBD,hB⟩:=h.1
  obtain ⟨A,hAS,hAD,hA⟩:=actual_param_group_coordinates h
  let T (i:Fin s):=Classical.choice (actual_param_initial_tree hn (A i) (hAS i) (hAD i) (hA i))
  exact actual_param_joint_tree_from_family R B hBS hBD hB T

end
end R604
