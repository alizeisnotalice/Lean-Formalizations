module
public import R604.HelperParamEndpointInterval
public import R604.HelperParamVectorGraph
public import R604.HelperParamChainTerminal

@[expose] public section
namespace R604
open Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

def paramLeafVector {m n D:ℕ}(T:ParamChainTerminal m n D)(j:ℕ)(y:Ambient m)(t:ℝ):Ambient n:=
  T.P.vector (min j T.b) y t

def paramLeafVectorExpr {m n D:ℕ}(T:ParamChainTerminal m n D)(C:SAExpr (m+1))(j:ℕ):SAExpr ((m+1)+n):=
  paramVectorExpr (fun i=>paramScalarRestrict (T.P.A (min j T.b) i) C)

def paramLeafVectorBudget (n D E:ℕ):ℕ:=1+n*(D+E+2)+(D+E+1)

theorem paramLeafVectorExpr_exact {m n D:ℕ}(hn:0<n)(T:ParamChainTerminal m n D)(C:SAExpr (m+1))(j:ℕ)
    (y:Ambient m)(t:ℝ)(v:Ambient n):
    (paramLeafVectorExpr T C j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔
      t∈paramFiber (T.P.S∩C.denotation) y∧v=paramLeafVector T j y t:=by
  have h:=paramVectorExpr_exact hn (fun i=>paramScalarRestrict (T.P.A (min j T.b) i) C)
    (fun i=>paramScalarRestrict_exact _ _ (T.P.hA _ (min_le_right _ _) i)) (cadTuplePoint y ![t]) v
  exact h

theorem paramLeafVectorExpr_bound {m n D E:ℕ}(T:ParamChainTerminal m n D)(C:SAExpr (m+1))
    (hCS:C.size≤E)(hCD:C.degree≤E)(j:ℕ):
    (paramLeafVectorExpr T C j).size≤paramLeafVectorBudget n D E∧(paramLeafVectorExpr T C j).degree≤paramLeafVectorBudget n D E:=by
  have h:∀i:Fin n,(paramScalarRestrict (T.P.A (min j T.b) i) C).size≤D+E+1∧
      (paramScalarRestrict (T.P.A (min j T.b) i) C).degree≤D+E+1:=
    fun i=>paramScalarRestrict_bound _ _ (T.P.hAS _ (min_le_right _ _) i) (T.P.hAD _ (min_le_right _ _) i) hCS hCD
  have H:=paramVectorExpr_bound (D:=D+E+1) (fun i=>paramScalarRestrict (T.P.A (min j T.b) i) C) (fun i=>(h i).1) (fun i=>(h i).2)
  rw [show D+E+1+1=D+E+2 by omega] at H
  refine ⟨H.1.trans ?_,H.2.trans ?_⟩ <;> unfold paramLeafVectorBudget <;> omega

end
end R604
