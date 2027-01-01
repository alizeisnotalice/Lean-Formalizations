module

public import Gap.Recovery.WeakChargePotentialObserved
public import Gap.Recovery.HeatObservationComposition

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- Scalar heat paired against a finite supported observation law permits
arbitrary round-volume integrable data. -/
theorem heatObservationLaw_integral_weak (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ,‖y‖ = Real.sqrt n) {r : ℝ} (hr : 0 < r)
    {f : Amb n → ℝ} (hf : Integrable f (round n)) :
    Integrable f (heatObservationLaw μ r) ∧
      (∫ x,f x ∂heatObservationLaw μ r) = ∫ y,heatApply (kernel n) r f y ∂μ := by
  let ν := round n
  let W := fun (p : Amb n × Amb n) => kernel n r p.1 p.2
  have hW : Continuous W := ((actual_heat_kernel hn).1 r hr).continuous
  let S : Set (Amb n) := Metric.sphere 0 (Real.sqrt n)
  have hKS : IsCompact S := isCompact_sphere _ _
  have hMS : MeasurableSet S := hKS.measurableSet
  have hμS : ∀ᵐ y ∂μ,y ∈ S := hμ.mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy
  have hνS : ∀ᵐ y ∂ν,y ∈ S := (round_support n).mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy
  obtain ⟨B,hB⟩ := (hKS.prod hKS).exists_bound_of_continuousOn hW.continuousOn
  have hWB : ∀ᵐ p ∂μ.prod ν,‖W p‖ ≤ B :=
    ((Measure.ae_prod_mem_iff_ae_ae_mem (hMS.prod hMS)).2
      (hμS.mono fun y hy => hνS.mono fun x hx => show (y,x) ∈ S ×ˢ S from ⟨hy,hx⟩)).mono hB
  have hp := hf.comp_snd μ
  have hp' : Integrable (fun p : Amb n × Amb n => W p*f p.2) (μ.prod ν) := by
    apply (hp.norm.const_mul B).mono' (hW.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    filter_upwards [hWB] with p hx
    change ‖W p*f p.2‖ ≤ B*‖f p.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let d := fun x => ∫ y,W (y,x) ∂μ
  have hd : Measurable d := hW.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have hd₀ : ∀ᵐ x ∂ν,0 ≤ d x := (round_support n).mono fun x hx =>
    integral_nonneg_of_ae (hμ.mono fun y hy => (kernel_positive hn hr hy hx).le)
  obtain ⟨C,hC⟩ := heatObservationLaw_le_scaled_volume hn μ hμ hr
  refine ⟨hf.of_measure_le_smul ENNReal.ofReal_ne_top hC,?_⟩
  change (∫ x,f x ∂ν.withDensity (fun x => ENNReal.ofReal (d x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x,d x*f x ∂ν := integral_congr_ae (hd₀.mono fun x hx => by
      rw [ENNReal.toReal_ofReal hx,smul_eq_mul])
    _ = ∫ x,∫ y,W (y,x)*f x ∂μ ∂ν := integral_congr_ae
      (ae_of_all _ fun x => (integral_mul_const (f x) _).symm)
    _ = ∫ y,∫ x,W (y,x)*f x ∂ν ∂μ := (integral_integral_swap hp').symm
    _ = _ := by simp only [W,ν,heatApply,ite_eq_right hr.ne']

end YauGap.Recovery
