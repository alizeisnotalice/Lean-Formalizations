module

public import Gap.Geometry.CommonAngleTail
public import Gap.Geometry.CommonHighBandPair
public import Gap.Angular.ActualAngularCutoffPoint

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

private theorem measureHeat_integrable_pairing {n : ℕ} {μ ν : Measure (Amb n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) : Integrable (measureHeat μ l) ν := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hν' : ∀ᵐ x ∂ν, x ∈ S := hν.mono (fun x hx => by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have he : measureHeat μ l = weightedHeatDensity (kernel n) μ (fun _ => 1) l := by
    funext y
    simp only [measureHeat,weightedHeatDensity,mul_one]
  have hC := (weightedHeatDensity_smooth hn hμ hl (contDiff_const (c := (1 : ℝ)))).continuous
  rw [he,← Measure.restrict_eq_self_of_ae_mem hν']
  exact hC.continuousOn.integrableOn_compact (isCompact_sphere _ _)

set_option maxHeartbeats 1100000 in
/-- Both genuine angular forms pair a masked central source with a
second source at cost at most the corresponding positive scalar pairing. -/
theorem common_masked_angles_le_scalar_pairing {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) (B : Transport.Range X c C T) {t l D : ℝ}
    (ht : t ∈ Ioc 0 T) (hl : 0 < l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = X.law) (m : MaskAt (centralBand c C s X.scale t) D F) :
    let ν := raw (ρ*H)
    let C₁ := D*(∫ y, measureHeat ν l y ∂X.law.restrict (centralBand c C s X.scale t))
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  let ν := raw (ρ*H)
  let μ := raw (ρ*(W*F))
  let σ := X.law.restrict (centralBand c C s X.scale t)
  have hμ : Charge (ρ*(W*F)) := (rho_charge p pair).mul (hW.mul m.charge)
  have hν : Charge (ρ*H) := (rho_charge p pair).mul hH
  let : IsFiniteMeasure ν := hν.finite
  let : IsFiniteMeasure μ := hμ.finite
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hS : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hBound : (∫ y, measureHeat ν l y ∂μ) ≤ D*(∫ y, measureHeat ν l y ∂σ) := by
    rw [integral_measureHeat_swap hn (raw_support _) (raw_support _) hl,
      integral_measureHeat_swap hn hS (raw_support _) hl,← integral_const_mul]
    apply integral_mono_ae (measureHeat_integrable_pairing hn (raw_support _) (raw_support _) hl)
      ((measureHeat_integrable_pairing hn hS (raw_support _) hl).const_mul D)
    filter_upwards [raw_support (ρ*H)] with y hy
    have hSet := Transport.band_measurable X B.hs.le c C t
    have hh := heat_mask hSet ((rho_charge p pair).mul hW) m hn hl hy
    rw [hLaw] at hh
    rw [mul_assoc,heat_raw hμ hl] at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := actual_angles_le_scalar hn p pair hl (hW.mul m.charge) hH
  have hE := actual_scalar_pairing_raw p pair hl (hW.mul m.charge) hH
  change _ = (∫ y, measureHeat ν l y ∂μ) at hE
  exact ⟨⟨h₁.1,h₁.2.trans (hE.trans_le hBound)⟩,⟨h₂.1,h₂.2.trans (hE.trans_le hBound)⟩⟩

end YauGap.Geometry
