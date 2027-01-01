module

public import Gap.Endpoint.PhaseMarker
public import Gap.Endpoint.DyadicOscillation

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Convert the real marker pairing and its two geometric errors to a
bound on the nonnegative phase. The real-to-extended-real conversion is
at the individual input, before any upper limits or frequency average. -/
theorem activation_lintegral_le_real_marker
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (u startMarker endMarker displacement : Ω → ℝ) (k : ℝ)
    (hu : ∀ᵐ x ∂π, 0 ≤ u x)
    (hm : Integrable (fun x => markerPhase (u x) (startMarker x) (endMarker x) k (displacement x)) π)
    (ha : Integrable (fun x => activationPhase (u x) k (displacement x)) π)
    (hs : Integrable (fun x => u x * |startMarker x - endMarker x|) π)
    (he : Integrable (fun x => u x * |startMarker x - u x|) π) :
    (∫⁻ x, ENNReal.ofReal (activationPhase (u x) k (displacement x)) ∂π) ≤
      ENNReal.ofReal |∫ x, markerPhase (u x) (startMarker x) (endMarker x) k (displacement x) ∂π| +
      ENNReal.ofReal (∫ x, u x * |startMarker x - endMarker x| ∂π) +
      ENNReal.ofReal (2 * ∫ x, u x * |startMarker x - u x| ∂π) := by
  let A := ∫ x, activationPhase (u x) k (displacement x) ∂π
  let B := ∫ x, markerPhase (u x) (startMarker x) (endMarker x) k (displacement x) ∂π
  let S := ∫ x, u x * |startMarker x - endMarker x| ∂π
  let E := ∫ x, u x * |startMarker x - u x| ∂π
  have hS : 0 ≤ S :=
    integral_nonneg_of_ae (hu.mono fun x hx => mul_nonneg hx (abs_nonneg _))
  have hE : 0 ≤ E :=
    integral_nonneg_of_ae (hu.mono fun x hx => mul_nonneg hx (abs_nonneg _))
  have hDiff : |B-A| ≤ S + 2 * E :=
    abs_heat_marker_integral_sub_activation π u startMarker endMarker displacement k hu hm ha hs he
  have hBound : A ≤ |B| + S + 2 * E := by
    linarith only [hDiff, (abs_le.mp hDiff).1, le_abs_self B]
  rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun x =>
      mul_nonneg (sq_nonneg (u x)) (sub_nonneg.mpr (Real.cos_le_one _)))]
  rw [← ENNReal.ofReal_add (abs_nonneg B) hS,
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg B) hS) (mul_nonneg (by norm_num) hE)]
  exact ENNReal.ofReal_le_ofReal hBound

/-- The two marker error limits following (P:32). The displacement error
has the same bound for every fixed frequency. The discrepant initial marker
is removed as the regularization parameter goes to zero. -/
theorem phase_limit_after_marker (actual : ℝ → ℕ → ℝ≥0∞)
    (marker : ℝ → ℝ → ℕ → ℝ)
    (moveError initialError : ℝ → ℕ → ℝ≥0∞) {M S : ℝ≥0∞}
    (hcomparison : ∀ k, ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] 0, ∀ᶠ i in atTop,
      actual k i ≤ ENNReal.ofReal |marker k δ i| + (moveError δ i + initialError δ i))
    (hMarker : ∀ k, iteratedUpper (𝓝[Ioi (0 : ℝ)] 0)
      (fun δ i => ENNReal.ofReal |marker k δ i|) ≤ M)
    (hMove : iteratedUpper (𝓝[Ioi (0 : ℝ)] 0) moveError ≤ S)
    (hInitial : iteratedUpper (𝓝[Ioi (0 : ℝ)] 0) initialError = 0) :
    ∀ k, limsup (actual k) atTop ≤ M + S := by
  intro k
  apply limsup_of_marker_comparison (𝓝[Ioi (0 : ℝ)] 0) (actual k)
    (fun δ i => ENNReal.ofReal |marker k δ i|) (fun δ i => moveError δ i + initialError δ i)
    (hcomparison k) (hMarker k)
  exact (iteratedUpper_add_le _ _ _).trans (by rw [hInitial, add_zero]; exact hMove)

/-- Finite annuli and the last remainder of §10 produce the leading
frequency-independent energy bound after removing the amplitude truncation.
The final frequency parameter is universal and may be fixed arbitrarily. -/
theorem fixed_frequency_energy_limit (pairing : ℝ → ℕ → ℕ → ℝ → ℕ → ℝ)
    (untruncated : ℝ → ℝ → ℕ → ℝ) (err : ℝ → ℕ → ℝ → ℕ → ℝ≥0∞)
    (tail : ℝ → ℕ → ℝ≥0∞) {C exponent h : ℝ} (hC : 0 ≤ C)
    (hexp : 0 < exponent) (hh : 0 < h) {E : ℝ≥0∞}
    (hAnnulus : ∀ k L j, iteratedUpper (𝓝[Ioi (0 : ℝ)] 0)
      (fun δ i => ENNReal.ofReal |pairing k L j δ i - pairing k L (j+1) δ i|) ≤
        ENNReal.ofReal (C * (dyadicHeatFraction h j) ^ exponent))
    (hRemainder : ∀ k L, ∃ CkL : ℝ, 0 ≤ CkL ∧ ∀ j,
      iteratedUpper (𝓝[Ioi (0 : ℝ)] 0) (fun δ i => ENNReal.ofReal |pairing k L j δ i|) ≤
        ENNReal.ofReal (CkL * (dyadicHeatFraction h j) ^ exponent))
    (happrox : ∀ k L, ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] 0, ∀ᶠ i in atTop,
      ENNReal.ofReal |untruncated k δ i| ≤ ENNReal.ofReal |pairing k L 0 δ i| + err k L δ i)
    (herror : ∀ k L, iteratedUpper (𝓝[Ioi (0 : ℝ)] 0) (err k L) ≤ E + tail k L)
    (htail : ∀ k, Tendsto (tail k) atTop (𝓝 0)) :
    ∀ k, iteratedUpper (𝓝[Ioi (0 : ℝ)] 0) (fun δ i => ENNReal.ofReal |untruncated k δ i|) ≤
      ENNReal.ofReal ((C / (1 - ((1 / 2 : ℝ) ^ exponent))) * h ^ exponent) + E := by
  intro k
  refine iteratedUpper_le_of_approximation (𝓝[Ioi (0 : ℝ)] 0)
    (fun δ i => ENNReal.ofReal |untruncated k δ i|)
    (fun L δ i => ENNReal.ofReal |pairing k L 0 δ i|) (err k) (tail k)
    (happrox k) ?_ (herror k) (htail k)
  intro L
  exact fixed_frequency_dyadic_assembly (fun k j δ i => pairing k L j δ i)
    hC hexp hh (fun k j => hAnnulus k L j) (fun k => hRemainder k L) k

end YauGap.Endpoint
