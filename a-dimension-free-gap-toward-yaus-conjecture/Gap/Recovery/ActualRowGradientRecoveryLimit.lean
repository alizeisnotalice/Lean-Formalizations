module

public import Gap.Recovery.RecoveryRowGradientBandBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff

/-- The actual conclusion (M:30), at every fixed observation fraction
interval. Its error budget is deduced from the amplitude-window
occupation and the physical heat density on each moving band. -/
theorem actual_limsup_row_recovery_gradient {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    (hρ₀ : ∀ k, ∀ᵐ x ∂round (n k), 0 ≤ (L k).ρ x)
    (hAmp : ∀ k i, i ∈ (L k).indices →
      ∀ᵐ t ∂logTime (L k).T, ∀ᵐ y ∂(L k).patch i t, (L k).f i y ∈ Icc c C)
    (g : (k : ℕ) → ι k → ℝ × Amb (n k) → ℝ) (hg : ∀ k i, Measurable (g k i))
    {a D B M E : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (hBands : ∀ k j,
      recoveryBracket (L k).indices (L k).weight (L k).T (fun i t =>
        let J := {x | (L k).f i x ∈ Icc (c/2) (2*C)} ∩ logarithmicDyadicBands (fun x => g k i (t,x)) j
        (∫⁻ x in J, ENNReal.ofReal ((L k).s*‖gradS ((L k).f i) x‖^2) ∂round (n k)) +
          ∫⁻ x in J, ENNReal.ofReal |(L k).b i x| ∂weighted (L k).ρ) ≤ ENNReal.ofReal B)
    (hDensity : ∀ k j i, i ∈ (L k).indices → ∀ᵐ t ∂logTime (L k).T,
      ∀ r ∈ Ioc 0 (1/2 : ℝ), ∀ᵐ x ∂round (n k),
        x ∈ logarithmicDyadicBands (fun x => g k i (t,x)) j →
          (∫ y,kernel (n k) (r*t) y x ∂(L k).patch i t) ≤
            D*((L k).s/t)*(t/(r*t))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2))
    (hDisp : ∀ d > 0, ∀ r ∈ Ioc 0 (1/2 : ℝ),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal (E*r^(49/200 : ℝ)))
    {h η : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1/4) (hη : 0 < η) :
    limsup (fun k => ∫⁻ r,(L k).gradient η r ∂recoveryAverageLaw h) atTop ≤
      ENNReal.ofReal (E*(2*h)^(49/200 : ℝ)) := by
  let G := D*(h⁻¹)^(51/100 : ℝ)*(∑' j : ℤ,Real.exp (-a*(j:ℝ)^2))
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hR : Ioc h (2*h) ⊆ Ioc 0 (1/2 : ℝ) := fun r hr =>
    ⟨hh.trans hr.1,hr.2.trans (by linarith only [hh₁])⟩
  apply limsup_recovery_gradient_bracket hc hC n hn ι L hAmp hh hη hM (mul_nonneg hG hB) hMass
  · intro k
    have h := (L k).errorAverage_from_row_heat_bands (hn k) (hρ₀ k) c C hh (hg k) ha hD
      (hBands k) (fun j i hi => (hDensity k j i hi).mono fun _ H r hr => H r (hR hr))
    rw [ENNReal.ofReal_mul hG]
    exact h
  · intro d hd r hr
    exact (hDisp d hd.1 r (hR hr)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((hR hr).1.le) hr.2 (by norm_num)) hE))

end YauGap.Recovery
