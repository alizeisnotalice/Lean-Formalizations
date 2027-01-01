module

public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Recovery.DisplacementEuclidean

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Heat Endpoint Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- The exact physical M.31 displacement bound for a closed scalar H¹
jet. Absolute continuity is used only to identify representatives on
the starting law in the passage to the limit. -/
theorem round_heat_displacement_trace_weak (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) (hAc : μ ≪ round n)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (h : VolumeHOne f df)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    Integrable (fun p : Amb n × Amb n => kernel n t p.1 p.2*(f p.2-f p.1)^2) (μ.prod (round n)) ∧
      (∫ y,∫ x,kernel n t y x*(f x-f y)^2 ∂round n ∂μ) ≤
        (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*t^(1-β)*(∫ x,‖df x‖^2 ∂round n) := by
  obtain ⟨U,hU,hMass,hGrad,hPoint⟩ := volumeHOne_ae_approximation h
  let roundMeasure := round n
  let ν := μ.prod roundMeasure
  let W : Amb n × Amb n → ℝ := fun p => kernel n t p.1 p.2
  let H : Amb n × Amb n → ℝ := fun p => f p.2-f p.1
  let V (j : ℕ) : Amb n × Amb n → ℝ := fun p => U j p.2-U j p.1
  let C := (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*t^(1-β)
  let E := fun j => C*(∫ x,‖gradS (U j) x‖^2 ∂roundMeasure)
  let E₀ := C*(∫ x,‖df x‖^2 ∂roundMeasure)
  have hW : Continuous W := ((actual_heat_kernel hn).1 t ht).continuous
  have hV (j : ℕ) : Continuous (V j) :=
    ((hU j).continuous.comp continuous_snd).sub ((hU j).continuous.comp continuous_fst)
  have hW₀ : 0 ≤ᵐ[ν] W := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := roundMeasure)).ae hμ,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := roundMeasure)).ae (round_support n)] with p hp₁ hp₂
    exact (kernel_positive hn ht hp₁ hp₂).le
  have hHm : AEStronglyMeasurable H ν :=
    (h.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      ((h.1.aestronglyMeasurable.mono_ac hAc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hPt : ∀ᵐ p ∂ν, Tendsto (fun j => V j p) atTop (𝓝 (H p)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := roundMeasure)).ae (hAc.ae_le hPoint),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := roundMeasure)).ae hPoint] with p hp₁ hp₂
    exact hp₂.sub hp₁
  have hC : 0 ≤ C := by unfold C; positivity
  have hE₀ : 0 ≤ E₀ := mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _)
  have hLp (j : ℕ) : MemLp (gradS (U j)) 2 roundMeasure :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have he := ((tendsto_toLp_of_norm_sq_difference hLp h.2.1 hGrad).norm.pow 2).const_mul C
  have hEL : Tendsto E atTop (𝓝 E₀) := by
    simpa only [E,E₀,norm_sq_toLp] using he
  have hInt (j : ℕ) : Integrable (fun p => W p*‖V j p‖^2) ν :=
    supported_heat_prod_integrable hμ (hW.mul ((hV j).norm.pow 2))
  have hCost (j : ℕ) : (∫ p,W p*‖V j p‖^2 ∂ν) ≤ E j := by
    rw [integral_prod _ (hInt j)]
    simpa only [W,V,E,C,Real.norm_eq_abs,sq_abs] using
      round_heat_displacement_trace hn hμ (hU j) hD hβ ht htT hDensity
  obtain ⟨hI,hBound⟩ := positive_trace_ae_limit hW.aestronglyMeasurable hW₀ hHm
    (fun j => (hV j).aestronglyMeasurable) hPt hE₀ hEL hInt hCost
  rw [integral_prod _ hI] at hBound
  exact ⟨by simpa only [W,H,Real.norm_eq_abs,sq_abs] using hI,
    by simpa only [W,H,E₀,C,Real.norm_eq_abs,sq_abs] using hBound⟩

end YauGap.Recovery
