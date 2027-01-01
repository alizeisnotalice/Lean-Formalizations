module
public import R604.ActualCurveComparisonData

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

def curveBadSet {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (u v:ℝ):Set (Ambient n):=
  ⋃i:Fin s,fiberFrequencyBad (D i).b (chainExtended (D i)) u v

theorem curveBadSet_measurable {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (u v:ℝ):MeasurableSet (curveBadSet D u v):=
  MeasurableSet.iUnion (fun i=>fiberFrequencyBad_measurable _ _ (fun j _=>chainExtended_continuous (D i) hac j) u v)

theorem curveComparison_good {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (hac:a<c)
    (hm:∀i,(D i).b<m) {u v t:ℝ} (huv:u<v) (ht:t∈Icc u v)
    (r:Fin s→ℝ) (ξ:Ambient n) (hGood:ξ∉curveBadSet D u v):
    ∃σ:Fin (curvePatternCount s m),∀j:Fin (curveFlatCount s m),curveComparisonJ s m j=σ→
      ∃i:Fin s,|curveComparisonCoeffs D u v t r j*⟪ξ,curveComparisonVectors D u v j⟫_ℝ|≤
        |r i*⟪ξ,chainExtended (D i) 0 t⟫_ℝ|:=by
  have hz:∀i:Fin s,∀j≤(D i).b,∀x∈Ioo u v,⟪ξ,chainExtended (D i) j x⟫_ℝ≠0:=by
    intro i j hj x hx h
    exact hGood (mem_iUnion.mpr ⟨i,j,hj,x,hx,h⟩)
  choose e he hExp hAbs using fun i:Fin s=>actual_chain_exact_decomposition (D i) hac huv ξ (hz i)
  let pat:Fin s→Fin m→Bool:=fun i j=>decide (e i j.val=v)
  let σ:Fin (curvePatternCount s m):=(curvePatternEquiv s m).symm pat
  have heq:∀i:Fin s,∀j<m,curveEndpointPattern s m u v σ i j=e i j:=by
    intro i j hj
    simp only [curveEndpointPattern,dif_pos hj,σ,Equiv.apply_symm_apply,pat]
    rcases he i j with h|h
    · rw [h]
      simp [huv.ne]
    · rw [h]
      simp
  refine ⟨σ,fun j hj=>?_⟩
  let p:=curveFlatEquiv s m j
  have hp:p.1=σ:=hj
  refine ⟨p.2.1,?_⟩
  change |(if p.2.2.val≤(D p.2.1).b then
    r p.2.1*chainCoefficient (D p.2.1) (curveEndpointPattern s m u v p.1 p.2.1) p.2.2.val 0 t else 0)*
    ⟪ξ,chainExtended (D p.2.1) p.2.2.val (curveEndpointPattern s m u v p.1 p.2.1 p.2.2.val)⟫_ℝ|≤_
  rw [hp]
  split
  · rename_i h
    have hCoeff:=chainCoefficient_endpoint_congr (D p.2.1) (curveEndpointPattern s m u v σ p.2.1) (e p.2.1)
      p.2.2.val 0 (fun k _ hk=>heq p.2.1 k (by omega)) t
    rw [hCoeff,heq p.2.1 p.2.2.val p.2.2.isLt]
    rw [mul_assoc,abs_mul,abs_mul (r p.2.1)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [←hAbs p.2.1 t ht]
    exact Finset.single_le_sum (f:=fun j=>|chainCoefficient (D p.2.1) (e p.2.1) j 0 t*⟪ξ,chainExtended (D p.2.1) j (e p.2.1 j)⟫_ℝ|)
      (fun _ _=>abs_nonneg _) (Finset.mem_range.mpr (by omega))
  · simp only [zero_mul,abs_zero,abs_mul];positivity

def curveComparisonSymbol {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (u v t:ℝ)
    (r:Fin s→ℝ):BoundedFrequencySymbol n:=
  actualAlternativeOperator (curveComparisonI s m) (curveComparisonJ s m) 1 le_rfl
    (curveComparisonVectors D u v) (curveComparisonCoeffs D u v t r)

theorem curveComparison_good_projection {n s m:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (hac:a<c) (hm:∀i,(D i).b<m) {u v t:ℝ} (huv:u<v) (ht:t∈Icc u v)
    (r:Fin s→ℝ) (f:AmbientL2 n):
    let S:=curveBadSet D u v
    let hS:=curveBadSet_measurable D hac u v
    let A:=actualBoundedMultiplier (actualSmoothGroupSymbol (fun i=>chainExtended (D i) 0 t) r)
    let L:=actualBoundedMultiplier (curveComparisonSymbol (m:=m) D u v t r)
    A f=L f+A (actualFrequencyProjection n S hS f)-L (actualFrequencyProjection n S hS f):=by
  have h:=actualAlternative_good_projection (curveComparisonI s m) (curveComparisonJ s m)
    1 le_rfl (curveComparisonVectors D u v) (curveComparisonCoeffs D u v t r)
    (fun i=>chainExtended (D i) 0 t) r (curveBadSet D u v) (curveBadSet_measurable D hac u v)
    (curveComparison_part s m) (curveComparison_expansion D hac hm u v t r)
  apply h
  filter_upwards [] with ξ
  intro hGood
  obtain ⟨σ,hσ⟩:=curveComparison_good D hac hm huv ht r ξ hGood
  exact ⟨σ,fun j hj=>by simpa using hσ j hj⟩

end
end R604
