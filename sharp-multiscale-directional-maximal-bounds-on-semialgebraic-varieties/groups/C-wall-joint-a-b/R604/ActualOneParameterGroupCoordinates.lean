module
public import R604.ActualCurveScalarFormula
public import R604.ActualMarkerGroupCarrier
public import R604.ActualAffineColumnQE

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def curveGroupCoordinateBudget (n s D:ℕ):ℕ:=
  (cadExistBlockBudgetPoly 2 (s*n)).eval (D+2)

/-- Extract every literal vector coordinate from the one-parameter
semialgebraic group graph, with a uniform fixed-dimensional
quantitative QE budget. All coordinates have the same actual domain. -/
theorem actual_one_parameter_group_coordinates {n s D:ℕ}{S:Set (Ambient 1)}{V:Ambient 1→Fin s→Ambient n}
    (h:GroupCarrier D 1 S V):
    ∃A:Fin s→Fin n→SAExpr 2,
      (∀j i,(A j i).size≤curveGroupCoordinateBudget n s D)∧
      (∀j i,(A j i).degree≤curveGroupCoordinateBudget n s D)∧
      (∀j i,CurveScalarFormula (scalarPoint ⁻¹' S) (fun t=>V (scalarPoint t) j i) (A j i)):=by
  obtain ⟨B,hBS,hBD,hB⟩:=h.2.1
  let U:Set (Ambient 0):=Set.univ
  let I:Ambient 0→Set ℝ:=fun _=>scalarPoint ⁻¹' S
  let X:Ambient 0→ℝ→Ambient (s*n):=fun _ t=>markerGroupEncode (V (scalarPoint t))
  have hBase:∀y:Ambient 0,∀t:ℝ,cadTuplePoint y ![t]=scalarPoint t:=by
    intro y t
    ext i;fin_cases i;rfl
  have hG:∀y:Ambient 0,∀t:ℝ,∀v:Ambient (s*n),
      B.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈U∧t∈I y∧v=X y t:=by
    intro y t v
    rw [hBase]
    change concatAmbient (scalarPoint t) v∈B.denotation ↔ _
    rw [hB]
    constructor
    · rintro ⟨z,hz,hEq⟩
      have hEq':concatAmbient z (markerGroupEncode (V z))=concatAmbient (scalarPoint t) v:=hEq
      obtain ⟨h1,h2⟩:=concatAmbient_injective_pair hEq'
      refine ⟨Set.mem_univ _,?_,?_⟩
      · simpa only [I,Set.mem_preimage,←h1] using hz
      · simpa only [X,←h1] using h2.symm
    · rintro ⟨_,ht,hv⟩
      exact ⟨scalarPoint t,ht,by rw [hv];rfl⟩
  have hCoordinate:∀j:Fin s,∀i:Fin n,∃C:SAExpr 2,
      C.size≤curveGroupCoordinateBudget n s D∧C.degree≤curveGroupCoordinateBudget n s D∧
      CurveScalarFormula (scalarPoint ⁻¹' S) (fun t=>V (scalarPoint t) j i) C:=by
    intro j i
    let ell:Ambient (s*n)→ₗ[ℝ]ℝ:=(ambientCoordCLM (finProdFinEquiv (j,i))).toLinearMap
    obtain ⟨C,hCS,hCD,hC⟩:=actual_affine_column_graph_quantitative U I X B hBS hBD hG ell 0
    refine ⟨C,hCS,hCD,fun t u=>?_⟩
    have hPoint:cadTuplePoint (0:Ambient 0) ![t,u]=scalarGraphPoint t u:=by
      ext k;fin_cases k <;> rfl
    rw [←hPoint]
    change cadTuplePoint (0:Ambient 0) ![t,u]∈C.denotation ↔_
    rw [hC,parameterizedScalarGraphOn_tuple_exact]
    have hEll:ell (X 0 t)=V (scalarPoint t) j i:=by
      change (markerGroupEncode (V (scalarPoint t))) (finProdFinEquiv (j,i))=_
      change markerGroupDecode (markerGroupEncode (V (scalarPoint t))) j i=_
      rw [markerGroupDecode_encode]
    rw [hEll,add_zero]
    simp [U,I]
  choose A hAS hAD hA using hCoordinate
  exact ⟨A,hAS,hAD,hA⟩

end
end R604
