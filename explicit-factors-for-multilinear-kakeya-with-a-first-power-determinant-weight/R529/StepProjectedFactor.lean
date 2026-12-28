module
public import R529.StepProjectedRows

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n d k:ℕ}

def projectedRowIntegral (A:RadialMatrix n d)(s a:ℝ)(x:Coord n)(E:Plane n k):ℝ≥0∞:=
  ∫⁻w:Fin k→RowSample n d,ENNReal.ofReal (projectedDet E (fun i=>sampleRow A a x (w i)))
    ∂Measure.pi (fun _:Fin k=>rowSampleMeasure n d s)

def StepDensity.higherRawFactor (P:StepDensity n)(A:RadialMatrix n P.degree)(k:ℕ)(p:Coord n×Plane n k):ℝ≥0∞:=
  (P.supportSet.indicator (fun x=>(ENNReal.ofReal (P.degree:ℝ))⁻¹^k*
    projectedRowIntegral A P.side ((n:ℝ)^2/P.side) x p.2)) p.1

set_option backward.isDefEq.respectTransparency false in
lemma projectedRow_integrand_measurable (A:RadialMatrix n d)(hA:IsUnit A)(a:ℝ):
    Measurable (fun p:(Coord n×Plane n k)×(Fin k→RowSample n d)=>
      ENNReal.ofReal (projectedDet p.1.2 (fun i=>sampleRow A a p.1.1 (p.2 i)))):=by
  let X:=(Coord n×Plane n k)×(Fin k→RowSample n d)
  have hx:Measurable (fun p:X=>p.1.1):=measurable_fst.comp measurable_fst
  have he:Measurable (fun p:X=>p.1.2):=measurable_snd.comp measurable_fst
  have hw(i:Fin k):Measurable (fun p:X=>p.2 i):=(measurable_pi_apply i).comp measurable_snd
  have hr(i:Fin k):Measurable (fun p:X=>sampleRow A a p.1.1 (p.2 i)):=
    (sampleRow_measurable A hA a).comp (hx.prodMk (hw i))
  have hm:Measurable (fun p:X=>fun i:Fin k=>sampleRow A a p.1.1 (p.2 i)):=Measurable.of_eval hr
  let H:X→Plane n k×(Fin k→Space n):=fun p=>(p.1.2,fun i=>sampleRow A a p.1.1 (p.2 i))
  have hH:Measurable H:=he.prodMk hm
  change Measurable (ENNReal.ofReal ∘ (fun p:Plane n k×(Fin k→Space n)=>projectedDet p.1 p.2) ∘ H)
  exact ENNReal.measurable_ofReal.comp ((projectedDet_measurable (n:=n) (k:=k)).comp hH)

lemma projectedRowIntegral_measurable (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(a:ℝ):
    Measurable (fun p:Coord n×Plane n k=>projectedRowIntegral A s a p.1 p.2):=by
  letI:Fact (0<s):=⟨hs⟩
  exact (projectedRow_integrand_measurable (k:=k) A hA a).lintegral_prod_right'

lemma StepDensity.higherRawFactor_measurable (P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A)(k:ℕ):
    Measurable (P.higherRawFactor A k):=by
  let f:Coord n×Plane n k→ℝ≥0∞:=fun p=>(ENNReal.ofReal (P.degree:ℝ))⁻¹^k*
    projectedRowIntegral A P.side ((n:ℝ)^2/P.side) p.1 p.2
  have hf:Measurable f:=measurable_const.mul (projectedRowIntegral_measurable A hA P.side_pos _)
  have he:P.higherRawFactor A k=(Prod.fst ⁻¹' P.supportSet).indicator f:=by
    funext p
    by_cases hp:p.1∈P.supportSet
    · rw [StepDensity.higherRawFactor,indicator_of_mem hp,indicator_of_mem (show p∈Prod.fst ⁻¹' P.supportSet from hp)]
    · rw [StepDensity.higherRawFactor,indicator_of_notMem hp,indicator_of_notMem (show p∉Prod.fst ⁻¹' P.supportSet from hp)]
  rw [he]
  exact hf.indicator (measurable_fst P.supportSet_measurable)

lemma abs_det_le_permutation_sum (M:Matrix (Fin k) (Fin k) ℝ):
    |M.det|≤∑σ:Equiv.Perm (Fin k),∏i:Fin k,|M (σ i) i|:=by
  rw [Matrix.det_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro σ hσ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,abs_prod]

lemma projectedRowIntegral_finite (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n)(E:Plane n k):
    projectedRowIntegral A s a x E<∞:=by
  letI:Fact (0<s):=⟨hs⟩
  let μ:=rowSampleMeasure n d s
  let Z:=fun p:RowSample n d=>sampleRow A a x p
  have hZ:Measurable Z:=(sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id)
  let f:Fin k→RowSample n d→ℝ≥0∞:=fun i p=>ENNReal.ofReal |inner ℝ (Z p) (planeFrame E i)|
  have hf(i:Fin k):Measurable (f i):=ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (Measurable.inner hZ (measurable_const : Measurable (fun _:RowSample n d=>planeFrame E i))))
  have hmass(i:Fin k):(∫⁻p,f i p ∂μ)<∞:=(sampleRow_moment A hA hs ha x (planeFrame E i)).trans_lt ENNReal.ofReal_lt_top
  have hpoint(w:Fin k→RowSample n d):ENNReal.ofReal (projectedDet E (fun i=>Z (w i)))≤
      ∑σ:Equiv.Perm (Fin k),∏i:Fin k,f (σ.symm i) (w i):=by
    rw [projectedDet_frame]
    apply (ENNReal.ofReal_le_ofReal (abs_det_le_permutation_sum _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _=>prod_nonneg fun i _=>abs_nonneg _)]
    apply Finset.sum_le_sum
    intro σ hσ
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>abs_nonneg _)]
    apply le_of_eq
    rw [←Equiv.prod_comp σ.symm]
    simp [f,frameEntries]
  unfold projectedRowIntegral
  apply (lintegral_mono hpoint).trans_lt
  rw [lintegral_finsetSum _ (f:=fun σ:Equiv.Perm (Fin k)=>fun w:Fin k→RowSample n d=>∏i,f (σ.symm i) (w i))
    (fun σ _=>Finset.measurable_fun_prod _ (fun i _=>(hf (σ.symm i)).comp (measurable_pi_apply i)))]
  apply ENNReal.sum_lt_top.mpr
  intro σ hσ
  rw [lintegral_fin_prod_separate k (fun _:Fin k=>μ) (fun i=>f (σ.symm i)) (fun i=>hf (σ.symm i))]
  exact ENNReal.prod_lt_top (fun i _=>hmass (σ.symm i))

lemma StepDensity.higherRawFactor_finite (P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A)(k:ℕ)(p:Coord n×Plane n k):
    P.higherRawFactor A k p<∞:=by
  unfold StepDensity.higherRawFactor
  by_cases hp:p.1∈P.supportSet
  · rw [indicator_of_mem hp]
    apply ENNReal.mul_lt_top
    · exact ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (show 0<(P.degree:ℝ) by exact_mod_cast P.degree_pos)))
    · exact projectedRowIntegral_finite A hA P.side_pos (div_nonneg (sq_nonneg _) P.side_pos.le) p.1 p.2
  · rw [indicator_of_notMem hp];exact ENNReal.zero_lt_top

end
end R529
