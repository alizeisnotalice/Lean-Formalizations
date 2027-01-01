module

public import Gap.Recovery.WeakHilbertHeatTests
public import Gap.Recovery.RecoveryBracketTransport

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weak M.35 heat replacement follows from the closed Hilbert
displacement trace on the actual observed starting law. -/
theorem fixedSpaceHeat_observed_differenceSq_weak (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,‖y‖ = Real.sqrt n)
    {F : Amb n → V} {E : Amb n → Fin (n+2) → V}
    (hFm : Measurable F) (hF : VolumeFixedHilbertHOne F E)
    {D β q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hq : 0 < q)
    (hDens : ∀ l > 0, l ≤ 2*q → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-β)) :
    Integrable (fun x => ‖F x-fixedSpaceHeat n q F x‖^2) (heatObservationLaw μ q) ∧
      (∫ x, ‖F x-fixedSpaceHeat n q F x‖^2 ∂heatObservationLaw μ q) ≤
        (2+2/(1-(2:ℝ)^(-((1-β)/2)))^2)*D*q^(1-β)*
          (∫ x,∑ i,‖E x i‖^2 ∂round n) := by
  let ν := heatObservationLaw μ q
  let : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have hν := heatObservationLaw_support μ q
  have hDen (l : ℝ) (hl : 0 < l) (hlq : l ≤ q) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y, kernel n l y x ∂ν) ≤ D*l^(-β) := by
    rw [heatObservationLaw_density hn μ hμ hq hl hx]
    exact (hDens (q+l) (by positivity) (by linarith only [hlq]) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl
        (by linarith only [hq.le]) (neg_nonpos.mpr hβ₀)) hD)
  obtain ⟨hI,hComp⟩ := round_heat_hilbert_displacement_trace_weak hn hν
    (withDensity_absolutelyContinuous _ _) hF hD hβ₁ hq le_rfl hDen
  have hM : AEStronglyMeasurable (fun x => ‖F x-fixedSpaceHeat n q F x‖^2) ν :=
    ((hFm.sub (fixedSpaceHeat_borel hn hq hFm)).norm.pow_const (2:ℕ)).aestronglyMeasurable
  have hPoint : ∀ᵐ x ∂ν, ‖F x-fixedSpaceHeat n q F x‖^2 ≤
      ∫ y,kernel n q x y*‖F y-F x‖^2 ∂round n :=
    hν.mono fun x hx => fixedSpaceHeat_differenceSq_weak hn hq hF.1 hx
  have hf := hI.integral_prod_left.mono' hM (hPoint.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx)
  exact ⟨hf,(integral_mono_ae hf hI.integral_prod_left hPoint).trans hComp⟩

end YauGap.Recovery
