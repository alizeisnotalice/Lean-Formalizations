module
public import R529.StepProjectedFactor
public import R529.ProjectedFrames

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n d k:ℕ}

lemma projectedRow_integrand_fixed_measurable (A:RadialMatrix n d)(hA:IsUnit A)(a:ℝ)(x:Coord n)(E:Plane n k):
    Measurable (fun w:Fin k→RowSample n d=>ENNReal.ofReal (projectedDet E (fun i=>sampleRow A a x (w i)))):=by
  let H:(Fin k→RowSample n d)→(Coord n×Plane n k)×(Fin k→RowSample n d):=fun w=>((x,E),w)
  have hH:Measurable H:=measurable_const.prodMk measurable_id
  change Measurable ((fun p:(Coord n×Plane n k)×(Fin k→RowSample n d)=>ENNReal.ofReal
    (projectedDet p.1.2 (fun i=>sampleRow A a p.1.1 (p.2 i)))) ∘ H)
  exact (projectedRow_integrand_measurable A hA a).comp hH

set_option backward.isDefEq.respectTransparency false in
lemma projectedRowIntegral_coordinate_dom (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(a:ℝ)(x:Coord n)(E:Plane n k):
    projectedRowIntegral A s a x E≤∑σ:Fin k↪Fin n,projectedRowIntegral A s a x (coordinatePlane σ):=by
  letI:Fact (0<s):=⟨hs⟩
  let Z:=fun p:RowSample n d=>sampleRow A a x p
  let μ:=Measure.pi (fun _:Fin k=>rowSampleMeasure n d s)
  let f:Plane n k→(Fin k→RowSample n d)→ℝ≥0∞:=fun E w=>
    ENNReal.ofReal (projectedDet E (fun i=>Z (w i)))
  have hf(E:Plane n k):Measurable (f E):=projectedRow_integrand_fixed_measurable A hA a x E
  change (∫⁻w,f E w ∂μ)≤∑σ:Fin k↪Fin n,∫⁻w,f (coordinatePlane σ) w ∂μ
  rw [←lintegral_finsetSum (f:=fun σ:Fin k↪Fin n=>f (coordinatePlane σ)) Finset.univ (fun σ _=>hf _)]
  apply lintegral_mono
  intro w
  have H:=projectedDet_coordinate_dom E (fun i=>Z (w i))
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun σ _=>projectedDet_nonneg _ _))

lemma StepDensity.higherRawFactor_coordinate_dom (P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A)(k:ℕ)(p:Coord n×Plane n k):
    P.higherRawFactor A k p≤∑σ:Fin k↪Fin n,P.higherRawFactor A k (p.1,coordinatePlane σ):=by
  unfold StepDensity.higherRawFactor
  by_cases hp:p.1∈P.supportSet
  · simp_rw [indicator_of_mem hp,←Finset.mul_sum]
    exact mul_le_mul' le_rfl (projectedRowIntegral_coordinate_dom A hA P.side_pos _ _ _)
  · simp [indicator_of_notMem hp]

end
end R529
