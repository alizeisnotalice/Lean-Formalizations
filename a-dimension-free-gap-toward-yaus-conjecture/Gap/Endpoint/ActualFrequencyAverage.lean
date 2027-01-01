module

public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Exact spherical specialization of the last phase-to-displacement
step. The dimension may vary throughout the input sequence. The mass input
is the activations' bracket from (10.9), and the frequency input is the
pointwise limsup for each fixed frequency preceding (M:28). -/
theorem round_heat_displacement_of_fixed_frequency
    (dim : ℕ → ℕ) (hDim : ∀ j, 0 < dim j)
    (τ : (j : ℕ) → Measure (Amb (dim j))) [∀ j, IsFiniteMeasure (τ j)]
    (hSupport : ∀ j, ∀ᵐ y ∂τ j, ‖y‖ = Real.sqrt (dim j))
    (indices : ℕ → Finset ℕ) (weight : ℕ → ℕ → ℝ≥0∞) (T : ℕ → ℝ)
    (u : (j : ℕ) → ℕ → ℝ → Amb (dim j) → ℝ≥0∞)
    (f : (j : ℕ) → ℕ → Amb (dim j) → ℝ)
    (hu : ∀ j i, Measurable
      (fun p : ℝ × (Amb (dim j) × Amb (dim j)) => u j i p.1 p.2.1))
    (hf : ∀ j i, Measurable (f j i))
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hmass : ∀ j, (∑ i ∈ indices j, weight j i * ∫⁻ t, ∫⁻ y,
      (u j i t y) ^ 2 ∂τ j ∂logTime (T j)) ≤ M)
    {C exponent : ℝ}
    (hfreq : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ k : ℝ,
      limsup (fun j => ∑ i ∈ indices j, weight j i * ∫⁻ t, ∫⁻ y, ∫⁻ x,
        ENNReal.ofReal (Heat.kernel (dim j) (r * t) x y) * (u j i t y) ^ 2 *
          cosineDefect k (f j i x - f j i y) ∂round (dim j) ∂τ j ∂logTime (T j)) atTop ≤
            ENNReal.ofReal (C * r ^ (exponent / 2))) :
    ∀ r, 0 < r → r ≤ 1 / 2 → ∀ d, 0 < d →
      limsup (fun j => ∑ i ∈ indices j, weight j i * ∫⁻ t, ∫⁻ y, ∫⁻ x,
          ENNReal.ofReal (Heat.kernel (dim j) (r * t) x y) * (u j i t y) ^ 2 *
            (if d < |f j i x - f j i y| then 1 else 0)
            ∂round (dim j) ∂τ j ∂logTime (T j)) atTop ≤
        ENNReal.ofReal ((2 * C) * r ^ (exponent / 2)) := by
  let law r j := roundHeatDisplacementLaw (indices j) (weight j) (T j) (τ j) (u j) (f j) r
  have hm : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ j, law r j univ ≤ M := by
    intro r hr _ j
    change roundHeatDisplacementLaw _ _ _ _ _ _ _ _ ≤ _
    rw [roundHeatDisplacementLaw_univ (hDim j) _ _ _ _ (hSupport j) _ _ hr (hu j) (hf j)]
    exact hmass j
  have hF : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ k : ℝ,
      limsup (fun j => ∫⁻ z, cosineDefect k z ∂law r j) atTop ≤
        ENNReal.ofReal (C * r ^ (exponent / 2)) := by
    intro r hr hrHalf k
    have he (j : ℕ) := lintegral_heatDisplacementLaw
      (indices j) (weight j) (T j) (round (dim j)) (τ j)
      (fun t x y => ENNReal.ofReal (Heat.kernel (dim j) t x y)) (u j) (f j) r
      (measurable_round_kernel_lintegral _ _) (hu j) (hf j) (cosineDefect k)
      (measurable_cosineDefect.comp (measurable_const.prodMk measurable_id))
    change limsup (fun j => ∫⁻ z, cosineDefect k z ∂heatDisplacementLaw
      (indices j) (weight j) (T j) (round (dim j)) (τ j)
      (fun t x y => ENNReal.ofReal (Heat.kernel (dim j) t x y)) (u j) (f j) r) atTop ≤ _
    simp only [he]
    exact hfreq r hr hrHalf k
  have htail := tolerance_independent_heat_displacement law hM hm hF
  intro r hr hrHalf d hd
  specialize htail r hr hrHalf d hd
  have he (j : ℕ) := heatDisplacementLaw_tail
    (indices j) (weight j) (T j) (round (dim j)) (τ j)
    (fun t x y => ENNReal.ofReal (Heat.kernel (dim j) t x y)) (u j) (f j) r
    (measurable_round_kernel_lintegral _ _) (hu j) (hf j) d
  change limsup (fun j => heatDisplacementLaw (indices j) (weight j) (T j)
      (round (dim j)) (τ j) (fun t x y => ENNReal.ofReal (Heat.kernel (dim j) t x y))
      (u j) (f j) r {z | d < |z|}) atTop ≤ _ at htail
  simpa only [he] using htail

end YauGap.Endpoint
