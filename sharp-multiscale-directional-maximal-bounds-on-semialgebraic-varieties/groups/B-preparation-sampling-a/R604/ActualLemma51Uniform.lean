module
public import R604.ActualUniformLogPolynomialBudgets

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cadUniformLogPrepared_scalar {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V){a c:ℝ}(hac:a<c)(hSub:Ioo a c⊆S y)
    (hNo:∀t∈Ioo a c,t∉cadUniformLogCut A hS hD y):
    ScalarLogderPrepared (g y) (Ioo a c) (markerDistance a c) (D+1):=by
  obtain ⟨hAn,hRel⟩:=actual_uniform_log_preparation_open A hS hD ha y hy hac hSub hNo
  refine ⟨hAn,?_⟩
  rcases hRel with h|⟨hN,hBound⟩
  · exact Or.inl h
  · refine Or.inr ⟨hN,?_⟩
    intro t ht
    apply (hBound t ht).trans
    apply div_le_div_of_nonneg_right _ (markerDistance_pos ht).le
    unfold scalarLogderConstant
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [sq_nonneg (D:ℝ)]

/-- Joint uniform original Lemma 5.1, with genuine arbitrary open
fibers and both unbounded-ray conventions. A single fixed-dimensional
quantifier-free semialgebraic cut relation has polynomial description
complexity and each fiber has polynomially many cuts. No smoothness,
choice of roots or preparation is assumed. -/
theorem actual_lemma_5_1_uniform_full {n D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)):
    ∃B:SAExpr (n+1),B.size≤(cadUniformLogFormulaBudgetPoly n).eval D∧B.degree≤(cadUniformLogFormulaBudgetPoly n).eval D∧
      ∃T:Ambient n→Finset ℝ,
        (∀y:Ambient n,(T y).card≤(cadUniformLogCardBudgetPoly n).eval D∧0∈T y∧
          ∀t:ℝ,B.holds (concatAmbient y (scalarPoint t))↔t∈T y)∧
        ∀y∈V,
          (∀a c:ℝ,a<c→Ioo a c⊆S y→(∀t∈Ioo a c,t∉T y)→ScalarLogderPrepared (g y) (Ioo a c) (markerDistance a c) (D+1))∧
          (∀a:ℝ,Ioi a⊆S y→(∀t∈Ioi a,t∉T y)→ScalarLogderPrepared (g y) (Ioi a) (fun t=>t-a) (D+1))∧
          (∀c:ℝ,Iio c⊆S y→(∀t∈Iio c,t∉T y)→ScalarLogderPrepared (g y) (Iio c) (fun t=>c-t) (D+1)):=by
  obtain ⟨A,hAS,hAD,ha⟩:=hS
  let B:=cadUniformLogCutFormula A hAS hAD
  let T:=cadUniformLogCut A hAS hAD
  have hB:=cadUniformLogCutFormula_bound A hAS hAD
  rw [←cadUniformLogFormulaBudgetPoly_eval] at hB
  refine ⟨B,hB.1,hB.2,T,?_,?_⟩
  · intro y
    refine ⟨?_,?_,?_⟩
    · rw [cadUniformLogCardBudgetPoly_eval]
      exact cadUniformLogCut_card A hAS hAD y
    · exact Finset.mem_insert_self _ _
    · exact cadUniformLogCutFormula_exact A hAS hAD y
  · intro y hy
    have H:∀a c:ℝ,a<c→Ioo a c⊆S y→(∀t∈Ioo a c,t∉T y)→ScalarLogderPrepared (g y) (Ioo a c) (markerDistance a c) (D+1):=
      fun a c hac hSub hNo=>cadUniformLogPrepared_scalar A hAS hAD ha y hy hac hSub hNo
    refine ⟨H,?_,?_⟩
    · intro a hs hNo
      apply scalarLogder_right_ray
      intro c hac
      exact H a c hac (fun t ht=>hs ht.1) (fun t ht=>hNo t ht.1)
    · intro c hs hNo
      apply scalarLogder_left_ray
      intro a hac
      exact H a c hac (fun t ht=>hs ht.2) (fun t ht=>hNo t ht.2)

end
end R604
