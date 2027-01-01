module
public import R604.ActualCurvePivotCuts
public import R604.ActualCADFreeChart
public import R604.ActualNormalizedChain

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def curveCoordVector {n:ℕ}(f:Fin n→ℝ→ℝ)(t:ℝ):Ambient n:=WithLp.toLp 2 (fun i=>f i t)

theorem curveCoordVector_apply {n:ℕ}(f:Fin n→ℝ→ℝ)(t:ℝ)(i:Fin n):curveCoordVector f t i=f i t:=rfl

theorem curveCoordVector_hasDerivAt {n:ℕ}{f f':Fin n→ℝ→ℝ}{t:ℝ}
    (H:∀i,HasDerivAt (f i) (f' i t) t):
    HasDerivAt (curveCoordVector f) (curveCoordVector f' t) t:=by
  have hD:HasDerivAt (fun t i=>f i t) (fun i=>f' i t) t:=hasDerivAt_pi.mpr H
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hD

def curveRatioBudget (D:ℕ):ℕ:=cadExistBlockBudget 2 2 (2*(D+4)+4)

def curveNormalizedColumn {n:ℕ} (f:Fin n→ℝ→ℝ)(i:Fin n)(σ:ℝ):Fin n→ℝ→ℝ:=
  fun j t=>f j t/(σ*f i t)

/-- Normalize at the selected actual maximum coordinate. Signed scale
one applies to initial directions, while a fixed sign gives a positive
absolute derivative weight. The exact ratio graph, bounded components,
and analytic ratios are produced without a graph premise. -/
theorem actual_curve_normalized_column {n D:ℕ}{S:Set ℝ}(f:Fin n→ℝ→ℝ)
    (A:Fin n→SAExpr 2)(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,CurveScalarFormula S (f i) (A i))
    {a c:ℝ}(hI:Ioo a c⊆S)(i:Fin n)(σ:ℝ)(hσ:|σ|=1)
    (hNZ:∀t∈Ioo a c,f i t≠0)
    (hMax:∀t∈Ioo a c,∀j,|f j t|≤|f i t|)
    (hAn:∀j,∀t∈Ioo a c,AnalyticAt ℝ (f j) t):
    ∃B:Fin n→SAExpr 2,
      (∀j,(B j).size≤curveRatioBudget D)∧(∀j,(B j).degree≤curveRatioBudget D)∧
      (∀j,CurveScalarFormula (Ioo a c) (curveNormalizedColumn f i σ j) (B j))∧
      (∀t∈Ioo a c,curveNormalizedColumn f i σ i t=σ)∧
      (∀t∈Ioo a c,∀j,|curveNormalizedColumn f i σ j t|≤1)∧
      (∀j,∀t∈Ioo a c,AnalyticAt ℝ (curveNormalizedColumn f i σ j) t)∧
      (∀t∈Ioo a c,curveCoordVector f t=(σ*f i t) • curveCoordVector (curveNormalizedColumn f i σ) t):=by
  have hσ0:σ≠0:=fun H=>by rw [H,abs_zero] at hσ;norm_num at hσ
  have hσsq:σ*σ=1:=by
    have H:=sq_abs σ
    rw [hσ] at H
    nlinarith
  let G:=fun j=>curveScalarRestriction (A j) a c
  have hG:∀j,CurveScalarFormula (Ioo a c) (f j) (G j):=by
    intro j
    have H:=curveScalarRestriction_exact (A j) (hA j) a c
    have hEq:S∩Ioo a c=Ioo a c:=Set.inter_eq_right.mpr hI
    rwa [hEq] at H
  have hGS:∀j,(G j).size≤D+4:=fun j=>(curveScalarRestriction_bound (A j) (hAS j) (hAD j) a c).1
  have hGD:∀j,(G j).degree≤D+4:=fun j=>(curveScalarRestriction_bound (A j) (hAS j) (hAD j) a c).2
  choose B hBS hBD hB using fun j=>actual_curve_scalar_ratio_formula (G j) (G i) σ hσ0 hNZ
    (hGS j) (hGD j) (hGS i) (hGD i) (hG j) (hG i)
  refine ⟨B,hBS,hBD,hB,?_,?_,?_,?_⟩
  · intro t ht
    unfold curveNormalizedColumn
    apply (div_eq_iff (mul_ne_zero hσ0 (hNZ t ht))).mpr
    rw [←mul_assoc,hσsq,one_mul]
  · intro t ht j
    rw [curveNormalizedColumn,abs_div,abs_mul,hσ,one_mul,div_le_iff₀ (abs_pos.mpr (hNZ t ht)),one_mul]
    exact hMax t ht j
  · intro j t ht
    exact (hAn j t ht).div ((analyticAt_const (v:=σ)).mul (hAn i t ht)) (mul_ne_zero hσ0 (hNZ t ht))
  · intro t ht
    ext j
    change f j t=(σ*f i t)*(f j t/(σ*f i t))
    field_simp [hσ0,hNZ t ht]

/-- A coordinatewise analytic derivative column is literally its
pointwise derivative; the full vector derivative follows by Pi. -/
theorem actual_curve_derivative_column {n D:ℕ}{a c:ℝ}(f:Fin n→ℝ→ℝ)
    (A:Fin n→SAExpr 2)(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,CurveScalarFormula (Ioo a c) (f i) (A i))
    (hAn:∀i,∀t∈Ioo a c,AnalyticAt ℝ (f i) t):
    ∃B:Fin n→SAExpr 2,
      (∀j,(B j).size≤cadQEBudget 2 (cadDerivativeBudget 0 D))∧
      (∀j,(B j).degree≤cadQEBudget 2 (cadDerivativeBudget 0 D))∧
      (∀j,CurveScalarFormula (Ioo a c) (deriv (f j)) (B j))∧
      (∀t∈Ioo a c,HasDerivAt (curveCoordVector f)
        (curveCoordVector (fun j=>deriv (f j)) t) t):=by
  choose B hBS hBD hB using fun j=>actual_curve_scalar_derivative_formula (A j) (hAS j) (hAD j) (hA j)
    isOpen_Ioo (fun t ht=>(hAn j t ht).differentiableAt)
  exact ⟨B,hBS,hBD,hB,fun t ht=>curveCoordVector_hasDerivAt (fun j=>(hAn j t ht).differentiableAt.hasDerivAt)⟩

end
end R604
