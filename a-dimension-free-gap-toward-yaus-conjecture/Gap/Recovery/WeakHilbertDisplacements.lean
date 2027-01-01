module

public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Recovery.WeakHilbertJet

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Heat Endpoint Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The exact physical M.31 displacement bound for a closed fixed-Hilbert H¹
jet. Absolute continuity is used only to identify representatives on
the starting law in the passage to the limit. -/
theorem round_heat_hilbert_displacement_trace_weak (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) (hAc : μ ≪ round n)
    {f : Amb n → H} {df : Amb n → Fin (n+2) → H} (h : VolumeFixedHilbertHOne f df)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    Integrable (fun p : Amb n × Amb n => kernel n t p.1 p.2*‖f p.2-f p.1‖^2) (μ.prod (round n)) ∧
      (∫ y,∫ x,kernel n t y x*‖f x-f y‖^2 ∂round n ∂μ) ≤
        (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*t^(1-β)*(∫ x,∑ i,‖df x i‖^2 ∂round n) := by
  obtain ⟨U,hU,_,hGrad,hPoint⟩ := volumeFixedHilbertHOne_approximation h
  let roundMeasure := round n
  let ν := μ.prod roundMeasure
  let W : Amb n × Amb n → ℝ := fun p => kernel n t p.1 p.2
  let H₀ : Amb n × Amb n → H := fun p => f p.2-f p.1
  let V (j : ℕ) : Amb n × Amb n → H := fun p => U j p.2-U j p.1
  let C := (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*t^(1-β)
  let E := fun j => C*(∫ x,fixedSpaceGradientEnergy (U j) x ∂roundMeasure)
  let E₀ := C*(∫ x,∑ i,‖df x i‖^2 ∂roundMeasure)
  have hW : Continuous W := ((actual_heat_kernel hn).1 t ht).continuous
  have hV (j : ℕ) : Continuous (V j) :=
    ((hU j).continuous.comp continuous_snd).sub ((hU j).continuous.comp continuous_fst)
  have hW₀ : 0 ≤ᵐ[ν] W := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := roundMeasure)).ae hμ,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := roundMeasure)).ae (round_support n)] with p hp₁ hp₂
    exact (kernel_positive hn ht hp₁ hp₂).le
  have hHm : AEStronglyMeasurable H₀ ν :=
    (h.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      ((h.1.aestronglyMeasurable.mono_ac hAc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hPt : ∀ᵐ p ∂ν, Tendsto (fun j => V j p) atTop (𝓝 (H₀ p)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := roundMeasure)).ae (hAc.ae_le hPoint),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := roundMeasure)).ae hPoint] with p hp₁ hp₂
    exact hp₂.sub hp₁
  have hC : 0 ≤ C := by unfold C; positivity
  have hE₀ : 0 ≤ E₀ := mul_nonneg hC (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEL : Tendsto E atTop (𝓝 E₀) := hGrad.const_mul C
  have hInt (j : ℕ) : Integrable (fun p => W p*‖V j p‖^2) ν :=
    supported_heat_prod_integrable hμ (hW.mul ((hV j).norm.pow 2))
  have hCost (j : ℕ) : (∫ p,W p*‖V j p‖^2 ∂ν) ≤ E j := by
    rw [integral_prod _ (hInt j)]
    simpa only [W,V,E,C] using
      round_heat_hilbert_displacement_trace hn μ hμ (hU j) hD hβ ht htT hDensity
  obtain ⟨hI,hBound⟩ := positive_trace_ae_limit hW.aestronglyMeasurable hW₀ hHm
    (fun j => (hV j).aestronglyMeasurable) hPt hE₀ hEL hInt hCost
  rw [integral_prod _ hI] at hBound
  exact ⟨by simpa only [W,H₀] using hI,
    by simpa only [W,H₀,E₀,C] using hBound⟩

/-- The independent-scale M.32 estimate on the closed physical Hilbert
H¹ jet, with the original possibly singular starting measure. -/
theorem round_heat_hilbert_displacement_moment_weak (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {f : Amb n → H} {df : Amb n → Fin (n+2) → H} (h : VolumeFixedHilbertHOne f df)
    {D β T r q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hr : 0 < r) (hrT : r ≤ T) (hq : 0 < q) (hqT : q ≤ T)
    (hDensity : ∀ l > 0, l ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l y x ∂μ) ≤ D*l^(-β)) :
    Integrable (fun p : Amb n × Amb n => kernel n r p.1 p.2*‖f p.2‖^2) (μ.prod (round n)) ∧
      (∫ y,∫ x,kernel n r y x*‖f x‖^2 ∂round n ∂μ) ≤
        (2+12/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*q^(1-β)*(∫ x,∑ i,‖df x i‖^2 ∂round n)+
          4*D*q^(-β)*(∫ x,‖f x‖^2 ∂round n) := by
  obtain ⟨U,hU,hMass,hGrad,hPoint⟩ := volumeFixedHilbertHOne_approximation h
  let v := round n
  let ν := μ.prod v
  let W : Amb n × Amb n → ℝ := fun p => kernel n r p.1 p.2
  let H₀ : Amb n × Amb n → H := fun p => f p.2
  let V (j : ℕ) : Amb n × Amb n → H := fun p => U j p.2
  let C := (2+12/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*q^(1-β)
  let C' := 4*D*q^(-β)
  let E := fun j => C*(∫ x,fixedSpaceGradientEnergy (U j) x ∂v)+C'*(∫ x,‖U j x‖^2 ∂v)
  let E₀ := C*(∫ x,∑ i,‖df x i‖^2 ∂v)+C'*(∫ x,‖f x‖^2 ∂v)
  have hW : Continuous W := ((actual_heat_kernel hn).1 r hr).continuous
  have hV (j : ℕ) : Continuous (V j) := (hU j).continuous.comp continuous_snd
  have hW₀ : 0 ≤ᵐ[ν] W := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := v)).ae hμ,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := v)).ae (round_support n)] with p hp₁ hp₂
    exact (kernel_positive hn hr hp₁ hp₂).le
  have hHm : AEStronglyMeasurable H₀ ν :=
    h.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hPt : ∀ᵐ p ∂ν, Tendsto (fun j => V j p) atTop (𝓝 (H₀ p)) :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := v)).ae hPoint
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hE₀ : 0 ≤ E₀ := add_nonneg
    (mul_nonneg hC (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg hC' (integral_nonneg fun _ => sq_nonneg _))
  have hEL : Tendsto E atTop (𝓝 E₀) := (hGrad.const_mul C).add (hMass.const_mul C')
  have hInt (j : ℕ) : Integrable (fun p => W p*‖V j p‖^2) ν :=
    supported_heat_prod_integrable hμ (hW.mul ((hV j).norm.pow 2))
  have hCost (j : ℕ) : (∫ p,W p*‖V j p‖^2 ∂ν) ≤ E j := by
    rw [integral_prod _ (hInt j)]
    have hJ := round_heat_hilbert_displacement_moment hn μ hμ (hU j) hD hβ₀ hβ hr hrT hq hqT hDensity
    simpa only [W,V,E,C,C',heatApply,ite_eq_right hr.ne'] using hJ
  obtain ⟨hI,hBound⟩ := positive_trace_ae_limit hW.aestronglyMeasurable hW₀ hHm
    (fun j => (hV j).aestronglyMeasurable) hPt hE₀ hEL hInt hCost
  rw [integral_prod _ hI] at hBound
  exact ⟨by simpa only [W,H₀] using hI,
    by simpa only [W,H₀,E₀,C,C'] using hBound⟩

end YauGap.Recovery
