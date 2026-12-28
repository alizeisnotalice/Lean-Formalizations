module
public import R529.StepProjectedDomination
public import R529.PlaneStretch
public import R529.StepMaxdet
public import R529.DeterminantMomentLower

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n d k:ℕ}

lemma projectedRow_stretch_lower (hn:0<n)(A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n)
    (T:Space n≃ₗ[ℝ] Space n)(hT:∀v:Space n,‖v‖≤(n:ℝ)*rowNorm A s a x (T v))(E:Plane n k):
    ENNReal.ofReal (inverseStretch T E*((n:ℝ)⁻¹)^k)≤projectedRowIntegral A s a x E:=by
  letI:Fact (0<s):=⟨hs⟩
  let μ:=rowSampleMeasure n d s
  let W:=inversePlane T E
  let S:=T.toContinuousLinearEquiv.toContinuousLinearMap
  let Z:RowSample n d→Space n:=fun p=>sampleRow A a x p
  let Z':RowSample n d→Space n:=fun p=>S.adjoint (Z p)
  have hZ:Measurable Z:=(sampleRow_measurable A hA a).comp (measurable_const.prodMk measurable_id)
  have hZ':Measurable Z':=S.adjoint.continuous.measurable.comp hZ
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  have hm(v:Space n):ENNReal.ofReal ((n:ℝ)⁻¹*‖v‖)≤∫⁻p,ENNReal.ofReal |inner ℝ (Z' p) v| ∂μ:=by
    have he(p:RowSample n d):inner ℝ (Z' p) v=inner ℝ (Z p) (T v):=S.adjoint_inner_left _ _
    simp_rw [he]
    change _≤∫⁻p,ENNReal.ofReal |inner ℝ (sampleRow A a x p) (T v)| ∂rowSampleMeasure n d s
    rw [sampleRow_moment A hA hs ha x (T v)]
    apply ENNReal.ofReal_le_ofReal
    rw [←div_eq_inv_mul,div_le_iff₀ hnr]
    nlinarith only [hT v]
  have H:=actual_determinant_moment_lower μ Z' hZ' (inv_nonneg.mpr hnr.le) hm k (planeFrame W) (planeFrame_orthonormal W)
  have he(w:Fin k→RowSample n d):ENNReal.ofReal (projectedDet E (fun i=>Z (w i)))=
      ENNReal.ofReal (inverseStretch T E)*ENNReal.ofReal |(frameEntries (fun i=>Z' (w i)) (planeFrame W)).det|:=by
    rw [projectedDet_stretch T E,projectedDet_frame,ENNReal.ofReal_mul (inverseStretch_pos T E).le]
  unfold projectedRowIntegral
  change _≤∫⁻w,ENNReal.ofReal (projectedDet E (fun i=>Z (w i))) ∂Measure.pi _
  simp_rw [he]
  rw [lintegral_const_mul _ (determinant_rows_measurable Z' hZ' (planeFrame W)),ENNReal.ofReal_mul (inverseStretch_pos T E).le]
  exact mul_le_mul' le_rfl H

lemma StepDensity.higherRawFactor_stretch_lower (P:StepDensity n)(hn:0<n)(A:RadialMatrix n P.degree)(hA:IsUnit A)
    (x:Coord n)(hx:0<P.value x)(T:Space n≃ₗ[ℝ] Space n)
    (hT:∀v:Space n,‖v‖≤(n:ℝ)*rowNorm A P.side ((n:ℝ)^2/P.side) x (T v))(E:Plane n k):
    ENNReal.ofReal (inverseStretch T E*((n:ℝ)*(P.degree:ℝ))⁻¹^k)≤P.higherRawFactor A k (x,E):=by
  have h:=projectedRow_stretch_lower hn A hA P.side_pos (div_nonneg (sq_nonneg _) P.side_pos.le) x T hT E
  rw [StepDensity.higherRawFactor,indicator_of_mem hx]
  have hdeg:0<(P.degree:ℝ):=by exact_mod_cast P.degree_pos
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have h0:ENNReal.ofReal (inverseStretch T E*((n:ℝ)*(P.degree:ℝ))⁻¹^k)=
    (ENNReal.ofReal (P.degree:ℝ))⁻¹^k*ENNReal.ofReal (inverseStretch T E*((n:ℝ)⁻¹)^k):=by
    rw [←ENNReal.ofReal_inv_of_pos hdeg,←ENNReal.ofReal_pow (inv_nonneg.mpr hdeg.le),
      ←ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hdeg.le) _)]
    congr 1
    rw [_root_.mul_inv_rev,mul_pow]
    ring
  rw [h0]
  exact mul_le_mul' le_rfl h

end
end R529
