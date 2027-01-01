module

public import Gap.Angular.RoundRotationHeat
public import Gap.Geometry.TensorHeatCovariance

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry InnerProductSpace
open scoped Topology

variable {n : ℕ}

theorem continuous_round_rotation_inv :
    Continuous (Inv.inv : RoundRotationGroup n → RoundRotationGroup n) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : RoundRotationGroup n => ContinuousLinearMap.adjoint (g : End n))
  exact (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal

/-- The relative rotation of two independent genuine heat rotations has
the double-time law. Inversion preserves the first of the two laws. -/
theorem round_relative_rotation_law (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    let L := roundRotationHeatLaw n hn
    ((L.law t).prod (L.law t)).map (fun p : RoundRotationGroup n × RoundRotationGroup n =>
      p.2 * p.1⁻¹) = L.law (2*t) := by
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let F := fun p : RoundRotationGroup n × RoundRotationGroup n => p.2 * p.1
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  have hInv : μ.map Inv.inv = μ := roundRotationHeatLaw_map_inv hn t
  have hmi : Measurable (Inv.inv : RoundRotationGroup n → RoundRotationGroup n) := by
    exact continuous_round_rotation_inv.measurable
  have hm : Measurable F := measurable_snd.mul measurable_fst
  have hmap : (μ.prod μ).map (Prod.map Inv.inv id) = μ.prod μ := by
    rw [← Measure.map_prod_map μ μ hmi measurable_id, Measure.map_id, hInv]
  change (μ.prod μ).map (F ∘ Prod.map Inv.inv id) = L.law (2*t)
  rw [← Measure.map_map hm (hmi.prodMap measurable_id), hmap]
  have hHalf := L.halfTime (2*t) (by positivity)
  rw [show 2*t/2=t by ring] at hHalf
  exact hHalf.symm

private theorem integrable_round_compact_product {G : Type*} [MeasurableSpace G]
    [TopologicalSpace G] [OpensMeasurableSpace G] [CompactSpace G] [T2Space G]
    (μ : Measure G) [IsFiniteMeasure μ] {F : Amb n × G → ℝ} (hF : Continuous F) :
    Integrable F ((round n).prod μ) := by
  let S : Set (Amb n) := Metric.sphere 0 (Real.sqrt n)
  have hs : IsCompact S := isCompact_sphere _ _
  have hSphere : ∀ᵐ x ∂round n, x ∈ S := by simpa [S, Metric.mem_sphere] using round_support n
  have hp : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ (univ : Set G) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hs.isClosed.measurableSet.prod MeasurableSet.univ)).2
      (hSphere.mono fun _ hx => Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := (round n).prod μ) (hs.prod isCompact_univ)
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hp] using hi

/-- Moving the intermediate center back by the first rotation converts
the two independent rotations in (P:25) into one double-time rotation.
This is an identity of integration against actual physical volume and
the constructed group probabilities. -/
theorem actual_round_center_rotation_composition_bounded (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n × RoundRotationGroup n → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ‖x‖ = Real.sqrt n → ∀ g, |F (x,g)| ≤ B) :
    let L := roundRotationHeatLaw n hn
    let μ := L.law t
    (∫ x, ∫ p : RoundRotationGroup n × RoundRotationGroup n,
      F ((p.1 : End n) x, p.2 * p.1⁻¹) ∂μ.prod μ ∂round n) =
      ∫ x, ∫ g, F (x,g) ∂L.law (2*t) ∂round n := by
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let _ : IsFiniteMeasure (μ.prod μ) := ⟨by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite (μ.prod μ) := IsFiniteMeasure.toSigmaFinite _
  let _ : SFinite (μ.prod μ) := inferInstance
  let G := RoundRotationGroup n
  let rel := fun p : G × G => p.2 * p.1⁻¹
  let R := fun q : Amb n × (G × G) => F ((q.2.1 : End n) q.1, rel q.2)
  let H := fun q : Amb n × (G × G) => F (q.1, rel q.2)
  have hci : Continuous (Inv.inv : G → G) := continuous_round_rotation_inv
  have hRel : Continuous rel := continuous_snd.mul (hci.comp continuous_fst)
  have hact : Continuous (fun q : Amb n × (G × G) => (q.2.1 : End n) q.1) :=
    (continuous_subtypeVal.comp continuous_snd.fst).clm_apply continuous_fst
  have hR : Measurable R := hF.comp (hact.prodMk (hRel.comp continuous_snd)).measurable
  have hH : Measurable H := hF.comp (continuous_fst.prodMk (hRel.comp continuous_snd)).measurable
  have hAE : ∀ᵐ x ∂(round n).prod (μ.prod μ), ‖x.1‖ = Real.sqrt n := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact (round_support n).mono fun _ hx => Eventually.of_forall fun _ => hx
    · exact measurableSet_eq_fun measurable_fst.norm measurable_const
  have hI₁ : Integrable R ((round n).prod (μ.prod μ)) := by
    apply Integrable.of_bound hR.aestronglyMeasurable B
    filter_upwards [hAE] with x hx
    rw [Real.norm_eq_abs]
    exact hB _ (by rwa [Unitary.norm_map]) _
  have hI₂ : Integrable H ((round n).prod (μ.prod μ)) := by
    apply Integrable.of_bound hH.aestronglyMeasurable B
    filter_upwards [hAE] with x hx
    rw [Real.norm_eq_abs]
    exact hB _ hx _
  change (∫ x, ∫ p, R (x,p) ∂μ.prod μ ∂round n) = _
  rw [integral_integral_swap hI₁]
  have hInner (p : G × G) : (∫ x, R (x,p) ∂round n) = ∫ x, H (x,p) ∂round n :=
    (measurePreserving_unitary_round p.1).integral_comp
      (Unitary.linearIsometryEquiv p.1).toHomeomorph.measurableEmbedding (fun x => F (x, rel p))
  simp_rw [hInner]
  rw [← integral_integral_swap hI₂]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ p, F (x,rel p) ∂μ.prod μ) = ∫ g, F (x,g) ∂L.law (2*t)
  have hLaw : (μ.prod μ).map rel = L.law (2*t) := round_relative_rotation_law hn ht
  rw [← hLaw]
  have hFc : Measurable (fun g : G => F (x,g)) := hF.comp (measurable_const.prodMk measurable_id)
  exact (integral_map hRel.measurable.aemeasurable hFc.aestronglyMeasurable).symm

theorem actual_round_center_rotation_composition (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n × RoundRotationGroup n → ℝ} (hF : Continuous F) :
    let L := roundRotationHeatLaw n hn
    let μ := L.law t
    (∫ x, ∫ p : RoundRotationGroup n × RoundRotationGroup n,
      F ((p.1 : End n) x, p.2 * p.1⁻¹) ∂μ.prod μ ∂round n) =
      ∫ x, ∫ g, F (x,g) ∂L.law (2*t) ∂round n := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hS : IsCompact S := isCompact_sphere _ _
  have hP := hS.prod (isCompact_univ : IsCompact (univ : Set (RoundRotationGroup n)))
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn hF.continuousOn
  exact actual_round_center_rotation_composition_bounded hn ht hF.measurable
    (fun x hx g => by rw [← Real.norm_eq_abs]; exact hB (x,g) ⟨by simpa [S, Metric.mem_sphere] using hx,mem_univ _⟩)

end YauGap.Endpoint
