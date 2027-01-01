module
public import R604.HelperParamFiberDerivative
public import R604.ActualOneParameterGroupCoordinates

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def paramGroupCoordinateBudget (m n s D:ℕ):ℕ:=
  (cadExistBlockBudgetPoly (m+2) (s*n)).eval (D+2)

theorem actual_param_group_coordinates {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (h:GroupCarrier D (m+1) S V):
    ∃A:Fin s→Fin n→SAExpr (m+2),
      (∀j i,(A j i).size≤paramGroupCoordinateBudget m n s D)∧
      (∀j i,(A j i).degree≤paramGroupCoordinateBudget m n s D)∧
      (∀j i,ParamScalarFormula S (fun x=>V x j i) (A j i)):=by
  obtain ⟨B,hBS,hBD,hB⟩:=h.2.1
  let U:Set (Ambient m):=Set.univ
  let I:Ambient m→Set ℝ:=paramFiber S
  let X:Ambient m→ℝ→Ambient (s*n):=fun y t=>markerGroupEncode (V (cadTuplePoint y ![t]))
  have hG:∀y:Ambient m,∀t:ℝ,∀v:Ambient (s*n),
      B.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈U∧t∈I y∧v=X y t:=by
    intro y t v
    change concatAmbient (cadTuplePoint y ![t]) v∈B.denotation ↔ _
    rw [hB]
    constructor
    · rintro ⟨z,hz,hEq⟩
      have hEq':concatAmbient z (markerGroupEncode (V z))=concatAmbient (cadTuplePoint y ![t]) v:=hEq
      obtain ⟨h1,h2⟩:=concatAmbient_injective_pair hEq'
      refine ⟨Set.mem_univ _,?_,?_⟩
      · simpa only [I,paramFiber,Set.mem_setOf_eq,←h1] using hz
      · simpa only [X,←h1] using h2.symm
    · rintro ⟨_,ht,hv⟩
      exact ⟨cadTuplePoint y ![t],ht,by rw [hv];rfl⟩
  have hCoordinate:∀j:Fin s,∀i:Fin n,∃C:SAExpr (m+2),
      C.size≤paramGroupCoordinateBudget m n s D∧C.degree≤paramGroupCoordinateBudget m n s D∧
      ParamScalarFormula S (fun x=>V x j i) C:=by
    intro j i
    let ell:Ambient (s*n)→ₗ[ℝ]ℝ:=(ambientCoordCLM (finProdFinEquiv (j,i))).toLinearMap
    obtain ⟨C,hCS,hCD,hC⟩:=actual_affine_column_graph_quantitative U I X B hBS hBD hG ell 0
    refine ⟨C,hCS,hCD,fun x u=>?_⟩
    obtain ⟨y,w,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
    have hw:w=![w 0]:=by funext j;fin_cases j;rfl
    rw [hw,paramTuple_one,cadTuplePoint_append]
    have he:Fin.lastCases u (![w 0]:Fin 1→ℝ)=![w 0,u]:=by funext i;fin_cases i <;> rfl
    rw [he]
    change cadTuplePoint y ![w 0,u]∈C.denotation ↔_
    rw [hC,parameterizedScalarGraphOn_tuple_exact]
    have hEll:ell (X y (w 0))=V (cadTuplePoint y ![w 0]) j i:=by
      change (markerGroupEncode (V (cadTuplePoint y ![w 0]))) (finProdFinEquiv (j,i))=_
      change markerGroupDecode (markerGroupEncode (V (cadTuplePoint y ![w 0]))) j i=_
      rw [markerGroupDecode_encode]
    rw [hEll,add_zero]
    simp [U,I,paramFiber]
  choose A hAS hAD hA using hCoordinate
  exact ⟨A,hAS,hAD,hA⟩

end
end R604
