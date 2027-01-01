module

public import Gap.Angular.WeakChargeDefect
public import Gap.Geometry.PhysicalAngularBoundary

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace NNReal Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection YauGap.Comparison YauGap.Transfer

variable {n : ℕ} {ρ f g : Amb n → ℝ} {A : Amb n → End n}

theorem signedPair_measurable (hf : Measurable f) (hg : Measurable g) {D : Comparison.Test n}
    (hD : Observable D) : Measurable (signedPair f g D) :=
  have hRot : Continuous (fun p : Amb n × TensorRotationGroup n ↦ (p.2 : End n) p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  ((hf.comp measurable_fst).mul (hg.comp hRot.measurable)).mul hD.cont.measurable

/-- The ambient rotation and the radial two-angle integral agree for
arbitrary measurable signed charges. -/
theorem measurable_angular_rotation_integral (hn : 0 < n) (h : SmoothPair ρ A)
    (l : ℝ) (hf : Measurable f) (hg : Measurable g) {D : Comparison.Test n} (hD : Observable D) :
    onAngles hn l ρ f g D =
      ∫ q, signedPair (ρ*f) (ρ*g) D q ∂(round n).prod (tensorHeatLaw n hn l.toNNReal) := by
  let L := roundRotationHeatLaw n hn
  let μ := L.law l
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn l.toNNReal
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let ω := Rotation.sphericalProbability (Amb n)
  let ρ₀ := ρ ∘ radial n
  let φ := Prod.map (radial n) (id : TensorRotationGroup n → TensorRotationGroup n)
  have hφ : Measurable φ := (continuous_radial n).measurable.prodMap measurable_id
  have hmap : (ω.prod μ).map φ = (round n).prod (tensorHeatLaw n hn l.toNNReal) := by
    rw [← Measure.map_prod_map ω μ (continuous_radial n).measurable measurable_id,Measure.map_id]
    rfl
  have hPair := signedPair_measurable (h.1.continuous.measurable.mul hf)
    (h.1.continuous.measurable.mul hg) hD
  rw [← hmap,integral_map hφ.aemeasurable hPair.aestronglyMeasurable]
  have hρm : Measurable ρ₀ := (h.1.continuous.comp (continuous_radial n)).measurable
  have hρ₀ (x : Metric.sphere (0 : Amb n) 1) : 0 ≤ ρ₀ x :=
    (h.2.2.2 (radial n x) (norm_radial x)).1.le
  change (∫ a, f (radial n a.1)*g (radial n (L.roundRotation a.2 a.1))*D (radial n a.1) a.2
      ∂weightedRotationMeasure ω μ (fun q x ↦ L.roundRotation q x) ρ₀) =
    ∫ a, signedPair (ρ*f) (ρ*g) D (radial n a.1,a.2) ∂ω.prod μ
  rw [integral_weightedRotationMeasure ω μ _ ρ₀ hρm (roundRotation_measurable L) hρ₀]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  rintro ⟨x,q⟩
  have hx : (q : End n) (radial n x) = radial n (L.roundRotation q x) := by
    change (q : End n) (Real.sqrt n • x.val) = Real.sqrt n • (q : End n) x.val
    exact map_smul _ _ _
  simp only [signedPair,Pi.mul_apply,hx,ρ₀,Function.comp_def]
  ring

set_option maxHeartbeats 950000 in
/-- The sampled rotation angle agrees with the scalar-minus-tensor heat
pairing for arbitrary measurable L² charges, including signed ones. -/
theorem weakChargeAngular_sampled (hn : 0 < n) (h : SmoothPair ρ A) (l : ℝ)
    {F G : RoundL2 n} (hf : Measurable f) (hg : Measurable g)
    (hF : F =ᵐ[round n] f) (hG : G =ᵐ[round n] g) :
    let μ := tensorHeatLaw n hn l.toNNReal
    angularScalarPair μ (weakChargeLoad h F) (weakChargeLoad h G) -
      angularTensorPair μ (weakChargeTensor h F) (weakChargeTensor h G) =
      RoundNormal.angularI n hn ρ A l (f ∘ radial n) (g ∘ radial n) := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let u := ρ*f
  let v := ρ*g
  let J (q : Amb n × TensorRotationGroup n) := u q.1*v ((q.2 : End n) q.1)
  let D (q : Amb n × TensorRotationGroup n) :=
    ⟪tensorCoordinates (complement A q.1),tensorCoordinates (rotateTensor q.2 (complement A) q.1)⟫_ℝ
  obtain ⟨hU,hUF⟩ := weakCharge_representatives h hF
  obtain ⟨hV,hVG⟩ := weakCharge_representatives h hG
  have hu : MemLp u 2 (round n) := (memLp_congr_ae hU).mp (Lp.memLp _)
  have hv : MemLp v 2 (round n) := (memLp_congr_ae hV).mp (Lp.memLp _)
  have hJ : Integrable J ((round n).prod μ) :=
    (hu.comp_measurePreserving measurePreserving_fst).integrable_mul
      (hv.comp_measurePreserving (rotation_marginal hn l.toNNReal))
  have hS : ∀ᵐ q ∂(round n).prod μ, ‖(q : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
    measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
  have hL : Integrable (signedPair u v (tangentLoss A)) ((round n).prod μ) := by
    have hMeas := signedPair_measurable (h.1.continuous.measurable.mul hf)
      (h.1.continuous.measurable.mul hg) (tangent_obs hn h)
    refine hJ.abs.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hS] with q hq
    change ‖J q * tangentLoss A q.1 q.2‖ ≤ |J q|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (losses_range hn h hq q.2).1.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (losses_range hn h hq q.2).1.2
  have hJD : Integrable (fun q ↦ J q * D q) ((round n).prod μ) := by
    refine (hJ.sub hL).congr (ae_of_all _ fun q ↦ ?_)
    change J q-signedPair u v (tangentLoss A) q = J q*D q
    unfold J D signedPair tangentLoss
    ring
  dsimp only
  rw [← (onAngles_eq (F := f) (W := g) hn h l).1,
    measurable_angular_rotation_integral hn h l hf hg (tangent_obs hn h),
    angularScalarPair,angularTensorPair,weakRotationVolumePair_eq _ _ _ _ hU hV,
    weakRotationVolumePair_eq _ _ _ _ hUF hVG]
  have hScalar : (∫ q,∫ x,⟪u x,angularScalarAction q (v ((q : End n) x))⟫_ℝ ∂round n ∂μ) =
      ∫ q,J q ∂(round n).prod μ := by
    rw [integral_prod_symm _ hJ]
    apply integral_congr_ae
    refine ae_of_all _ fun q ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact Real.inner_apply _ _
  have hTensor : (∫ q,∫ x,⟪tensorCoordinates (normalChargeTensor ρ A f x),
      angularTensorAction q (tensorCoordinates (normalChargeTensor ρ A g ((q : End n) x)))⟫_ℝ ∂round n ∂μ) =
      ∫ q,J q*D q ∂(round n).prod μ := by
    rw [integral_prod_symm _ hJD]
    apply integral_congr_ae
    refine ae_of_all _ fun q ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ⟪tensorCoordinates (normalChargeTensor ρ A f x),
      angularTensorAction q (tensorCoordinates (normalChargeTensor ρ A g ((q : End n) x)))⟫_ℝ = J (x,q)*D (x,q)
    unfold normalChargeTensor J D
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right,Pi.mul_apply,u,v]
    rw [angularTensorAction_apply]
    ring
  rw [hScalar,hTensor,← integral_sub hJ hJD]
  apply integral_congr_ae
  refine ae_of_all _ fun q ↦ ?_
  change J q-J q*D q = signedPair u v (tangentLoss A) q
  unfold J D signedPair tangentLoss
  ring

end YauGap.Geometry
