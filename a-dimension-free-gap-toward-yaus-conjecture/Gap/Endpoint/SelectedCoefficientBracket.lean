module

public import Gap.Endpoint.SelectedCoefficientApproximation
public import Gap.Endpoint.CoefficientBracketLimit
public import Gap.Endpoint.SelectedCoefficientSchedule

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal Topology

private theorem exists_coefficient_tolerance {E C G : ℝ} (hE : 0 < E)
    (hC : 0 ≤ C) (hG : 0 ≤ G) :
    ∃ δ > 0, ENNReal.ofReal C*(ENNReal.ofReal G*ENNReal.ofReal δ+
      ENNReal.ofReal (δ^2)*3) ≤ ENNReal.ofReal E := by
  let δ := min (1:ℝ) (E/((C+1)*(G+3)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ E/((C+1)*(G+3)) := min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  have hp : (C+1)*(G+3)*δ ≤ E := by
    rw [mul_comm _ δ]
    exact (le_div_iff₀ (by positivity)).mp hδ₂
  have hq : G*δ+δ^2*3 ≤ (G+3)*δ := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul hG,← ENNReal.ofReal_mul (sq_nonneg δ),
    ← ENNReal.ofReal_add (mul_nonneg hG hδ.le) (by positivity),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*((G+3)*δ) := mul_le_mul_of_nonneg_left hq hC
    _ ≤ (C+1)*((G+3)*δ) := by gcongr; linarith only
    _ = (C+1)*(G+3)*δ := by ring
    _ ≤ E := hp

/-- Actual coefficients for (10.7) and (10.13) on every late fixed
order, for every retained finite sublist. The nonnegative cutoff
weight may be instantaneous or use the genuine log-time bracket. -/
theorem selected_coefficient_bracket (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ)
    (R : ℕ → Finset ℕ) (time : ℕ → Measure ℝ) [∀ k, SFinite (time k)]
    (weight : ∀ k, ℕ → ℝ → Amb (I k).dim → ℝ≥0∞)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {lo hi E C : ℝ} {L : NNReal} {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hE : 0 < E) (hC : 0 ≤ C)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζ : ∀ y, |ζ y| ≤ 1) (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    (hW : ∀ k i, i ∈ R k → Measurable (Function.uncurry (weight k i)))
    (hOver : ∀ᶠ k in atTop, ∀ᵐ x ∂responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k),
      ∑ i ∈ R k, ∫⁻ t, weight k i t x ∂time k ≤ ENNReal.ofReal C) :
    ∀ᶠ j : ℕ in atTop, ∃ hj : 0 < j, ∃ ε : ℝ, ∃ hε : 0 < ε, ε ≤ 1 ∧
      ∃ θ > 0, θ ≤ 1/(128*((j:ℝ)+1)) ∧ ∀ᶠ k in atTop,
        let h := (I k).pair
        let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
        let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
        let hr := mul_pos (half_pos hε) (r.scale_pos k)
        let V := weightedH2Value (p k)
        let z := baseMaskGraph (r.smooth k).2.1 hj
        let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
          (retainedMaskLabel i)
        let ν := responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
        ∃ N : ℕ, ∃ up un : ℕ → RoundDomain (I k).dim,
          (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) ε (q i-up i) x) ∧
            (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) ε (-q i-un i) x)) ∧
          R k ⊆ Finset.range N ∧
          let G i := resolvedClippedInput (p k) (2*θ) (up i)-resolvedClippedInput (p k) (2*θ) (un i)
          let F i := weightedPhysicalResolvent hn (p k) h.1.continuous hr (G i)
          let H i := V (physicalTailMarker hn (p k) h hr (2*θ) (Finset.Ico ((j+1)/2) N) up un i)
          (∑ i ∈ R k, ∫⁻ t, ∫⁻ x, weight k i t x *
            ENNReal.ofReal (‖D₀ (r.a k x/amplitudeLevel i)-ζ (H i x) • D₀ (F i x)‖^2) ∂ν ∂time k) ≤
            ENNReal.ofReal E := by
  classical
  let Nmin k := (R k).sup id+1
  have hNmin (k i : ℕ) (hi : i ∈ R k) : i < Nmin k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  obtain ⟨δ,hδ,hSmall⟩ := exists_coefficient_tolerance hE hC (sq_nonneg (2*(L:ℝ)*hi))
  filter_upwards [selected_coefficient_approximation I r p Nmin hL hLo hHi hδ hSupport hζ₁ hζ₀]
    with j hj
  obtain ⟨hj,ε,hε,hε₁,θ,hθ,hθ₁,hLate⟩ := hj
  refine ⟨hj,ε,hε,hε₁,θ,hθ,hθ₁,?_⟩
  filter_upwards [hLate,hOver,selected_responseGradientLaw_total I r] with k hCoeff hOverlap hMass
  dsimp only at hCoeff ⊢
  obtain ⟨N,hN,up,un,S,hS,hSM,hSigns,hPointwise⟩ := hCoeff
  refine ⟨N,up,un,hSigns,fun i hi => Finset.mem_range.mpr ((hNmin k i hi).trans_le hN),?_⟩
  let : IsFiniteMeasure (responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)) :=
    ⟨hMass.trans_lt (by simp)⟩
  exact (squared_coefficient_bracket (responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k))
    (time k) (R k) (weight k) (fun i x => r.a k x/amplitudeLevel i) _ _
    hL hLo hHi hδ.le hζ hSupport hS hSM hMass
    (hPointwise.mono fun x hx hxS i hi => hx hxS i ((hNmin k i hi).trans_le hN)) (hW k) hOverlap).trans hSmall

/-- The phase may be chosen after the same prescribed obstacle schedule
and weights. Both logarithmic time and the fixed-time positive coefficient
bracket satisfy this estimate for any of the actual schedule witnesses. -/
theorem coefficient_bracket_fixed_schedule (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (K : NNReal)
    (R : ℕ → Finset ℕ) (time : ℕ → Measure ℝ) [∀ k, SFinite (time k)]
    (weight : ∀ k, ℕ → ℝ → Amb (I k).dim → ℝ≥0∞)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {lo hi E C : ℝ} {L : NNReal} {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hE : 0 < E) (hC : 0 ≤ C)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζ : ∀ y, |ζ y| ≤ 1) (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    (hW : ∀ k i, i ∈ R k → Measurable (Function.uncurry (weight k i)))
    (hOver : ∀ᶠ k in atTop, ∀ᵐ x ∂responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k),
      ∑ i ∈ R k, ∫⁻ t, weight k i t x ∂time k ≤ ENNReal.ofReal C) :
    ∀ᶠ j : ℕ in atTop, ∀ hj : 0 < j,
      let P := coefficientOrderParameters K j
      ∀ᶠ k in atTop,
        let h := (I k).pair
        let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
        let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
        let hr := mul_pos (half_pos P.ε_pos) (r.scale_pos k)
        let V := weightedH2Value (p k)
        let z := baseMaskGraph (r.smooth k).2.1 hj
        let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
          (retainedMaskLabel i)
        let ν := responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
        ∀ (N : ℕ), R k ⊆ Finset.range N → (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) →
          ∀ up un : ℕ → RoundDomain (I k).dim,
            (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (q i-up i) x) ∧
              (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (-q i-un i) x) ∧
              (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) h.1.continuous (r.s k) (q i) x| ≤
                baseMaskPointwiseBound j)) →
            let HGraph i := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) N) up un i
            (∑ i : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k) (amplitudeErrorGraphs
              (amplitudeLevel i.1) (z i.1) (q i.1) (up i.1) (un i.1) (HGraph i.1) i.2))^2)
              ≤ coefficientGraphError K j →
            let G i := resolvedClippedInput (p k) (2*P.θ) (up i)-resolvedClippedInput (p k) (2*P.θ) (un i)
            let F i := weightedPhysicalResolvent hn (p k) h.1.continuous hr (G i)
            let H i := V (HGraph i)
            (∑ i ∈ R k, ∫⁻ t, ∫⁻ x, weight k i t x *
              ENNReal.ofReal (‖D₀ (r.a k x/amplitudeLevel i)-ζ (H i x) • D₀ (F i x)‖^2) ∂ν ∂time k) ≤
              ENNReal.ofReal E := by
  obtain ⟨δ,hδ,hSmall⟩ := exists_coefficient_tolerance hE hC (sq_nonneg (2*(L:ℝ)*hi))
  filter_upwards [coefficient_approximation_fixed_schedule I r p K hL hLo hHi hδ hSupport hζ₁ hζ₀]
    with j hj
  intro hj₀
  filter_upwards [hj hj₀,hOver,selected_responseGradientLaw_total I r] with k hCoeff hOverlap hMass
  dsimp only at hCoeff ⊢
  intro N hN hTop up un hSign hGraph
  obtain ⟨S,hS,hSM,hPointwise⟩ := hCoeff N hTop up un hSign hGraph
  let : IsFiniteMeasure (responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)) :=
    ⟨hMass.trans_lt (by simp)⟩
  exact (squared_coefficient_bracket (responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k))
    (time k) (R k) (weight k) (fun i x => r.a k x/amplitudeLevel i) _ _
    hL hLo hHi hδ.le hζ hSupport hS hSM hMass
    (hPointwise.mono fun x hx hxS i hi => hx hxS i (Finset.mem_range.mp (hN hi))) (hW k) hOverlap).trans hSmall

end YauGap.Endpoint
