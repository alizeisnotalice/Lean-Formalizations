module

public import Gap.Geometry.PhysicalAngularBoundary

/-! # Absolute rotation-heat pairing dominated by the scalar mass pairing -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem charge_memLp {f : Amb n → ℝ} (hf : Charge f) : MemLp f 2 (round n) := by
  obtain ⟨M,hM⟩ := hf.bdd
  exact MemLp.of_bound hf.meas.aestronglyMeasurable M
    ((round_support n).mono fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx)

theorem physicalRotationPair_integrable (K : TensorRotationGroup n → E →L[ℝ] E)
    (hK : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2))
    (hIso : ∀ g, Isometry (K g)) (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    {u v : Amb n → E} (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n)) :
    Integrable (fun g => ∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n) μ := by
  refine (weakRotationIntegrand_integrable K hK hIso μ (hu.toLp u) (hv.toLp v)).congr ?_
  refine ae_of_all _ fun g => ?_
  change ⟪hu.toLp u,rotationVolumeL2 K g (hv.toLp v)⟫_ℝ = _
  rw [weakRotationIntegrand_eq]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,(measurePreserving_unitary_round g).quasiMeasurePreserving.ae_eq_comp
    hv.coeFn_toLp] with x hx hy
  change hv.toLp v ((g : End n) x) = v ((g : End n) x) at hy
  rw [hx,hy]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem physicalRotationPair_spatial_integrable (K : TensorRotationGroup n → E →L[ℝ] E)
    (g : TensorRotationGroup n) {u v : Amb n → E} (hu : MemLp u 2 (round n))
    (hv : MemLp v 2 (round n)) :
    Integrable (fun x => ⟪u x,K g (v ((g : End n) x))⟫_ℝ) (round n) := by
  refine (L2.integrable_inner (hu.toLp u) (rotationVolumeL2 K g (hv.toLp v))).congr ?_
  filter_upwards [hu.coeFn_toLp,rotationVolumeL2_ae K g (hv.toLp v),
    (measurePreserving_unitary_round g).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp] with x hx hy hz
  change hv.toLp v ((g : End n) x) = v ((g : End n) x) at hz
  rw [hx,hy,hz]

theorem physicalRotationPair_abs_le (K : TensorRotationGroup n → E →L[ℝ] E)
    (hK : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2))
    (hIso : ∀ g, Isometry (K g)) (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    {u v : Amb n → E} (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n))
    {f w : Amb n → ℝ} (hf : Charge f) (hw : Charge w)
    (hU : ∀ᵐ x ∂round n, ‖u x‖ ≤ f x) (hV : ∀ᵐ x ∂round n, ‖v x‖ ≤ w x) :
    |∫ g,∫ x,⟪u x,K g (v ((g : End n) x))⟫_ℝ ∂round n ∂μ| ≤
      ∫ g,∫ x,f x*w ((g : End n) x) ∂round n ∂μ := by
  have hfi := charge_memLp hf
  have hwi := charge_memLp hw
  let U g x := ⟪u x,K g (v ((g : End n) x))⟫_ℝ
  let F (g : TensorRotationGroup n) (x : Amb n) := f x*w ((g : End n) x)
  have hJ (g : TensorRotationGroup n) : Integrable (F g) (round n) := by
    simpa only [F,angularScalarAction,ContinuousLinearMap.id_apply,Real.inner_apply] using
      physicalRotationPair_spatial_integrable angularScalarAction g hfi hwi
  have hJi : Integrable (fun g => ∫ x,F g x ∂round n) μ := by
    simpa only [F,angularScalarAction,ContinuousLinearMap.id_apply,Real.inner_apply] using
      physicalRotationPair_integrable angularScalarAction angularScalarAction_continuous.measurable
        angularScalarAction_isometry μ hfi hwi
  have hUi := physicalRotationPair_integrable K hK hIso μ hu hv
  change |∫ g,∫ x,U g x ∂round n ∂μ| ≤ ∫ g,∫ x,F g x ∂round n ∂μ
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hUi.abs hJi ?_)
  refine ae_of_all _ fun g => abs_integral_le_integral_abs.trans
    (integral_mono_ae (physicalRotationPair_spatial_integrable K g hu hv).abs (hJ g) ?_)
  filter_upwards [hU,(measurePreserving_unitary_round g).quasiMeasurePreserving.ae hV] with x hx hy
  change ‖v ((g : End n) x)‖ ≤ w ((g : End n) x) at hy
  have hNorm : ‖K g (v ((g : End n) x))‖ = ‖v ((g : End n) x)‖ := calc
    _ = dist (K g (v ((g : End n) x))) (K g 0) := by rw [map_zero,dist_zero_right]
    _ = dist (v ((g : End n) x)) 0 := (hIso g).dist_eq _ _
    _ = _ := dist_zero_right _
  exact (abs_real_inner_le_norm (u x) (K g (v ((g : End n) x)))).trans
    (by rw [hNorm]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

end YauGap.Geometry
