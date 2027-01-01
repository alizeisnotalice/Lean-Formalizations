module
public import R604.ActualCurveScalarFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section

def curveScalarPositiveRaw (A:SAExpr 2):SAExpr 2:=.conj A (.gtZero (MvPolynomial.X 1))

theorem actual_curve_scalar_positive_formula {S:Set ℝ}{f:ℝ→ℝ}{D:ℕ}
    (A:SAExpr 2)(hAS:A.size≤D)(hAD:A.degree≤D)(hA:CurveScalarFormula S f A):
    ∃C:SAExpr 1,C.size≤cadQEBudget 1 (D+2)∧C.degree≤cadQEBudget 1 (D+2)∧
      ∀t,C.holds (scalarPoint t)↔t∈S∧0<f t:=by
  have hS:(curveScalarPositiveRaw A).size≤D+2:=by simp [curveScalarPositiveRaw,SAExpr.size];omega
  have hD:(curveScalarPositiveRaw A).degree≤D+2:=by
    simp only [curveScalarPositiveRaw,SAExpr.degree]
    exact max_le (hAD.trans (by omega)) (by simp)
  let C:=cadExistsFormula (curveScalarPositiveRaw A) hS hD
  have hC:=cadExistsFormula_bound (curveScalarPositiveRaw A) hS hD
  refine ⟨C,hC.1,hC.2,fun t=>?_⟩
  unfold C
  rw [cadExistsFormula_exact]
  simp_rw [scalarGraphPoint_concat]
  have hEq:∀u,(curveScalarPositiveRaw A).holds (scalarGraphPoint t u)↔(t∈S∧u=f t)∧0<u:=by
    intro u
    change A.holds (scalarGraphPoint t u)∧0<saEval (MvPolynomial.X 1) (scalarGraphPoint t u)↔_
    rw [hA t u]
    simp [saEval,scalarGraphPoint]
  simp_rw [hEq]
  exact ⟨fun ⟨u,⟨ht,hu⟩,hPos⟩=>⟨ht,hu ▸ hPos⟩,fun ⟨ht,hPos⟩=>⟨f t,⟨ht,rfl⟩,hPos⟩⟩

end
end R604
