module

public import Gap.Endpoint.CoefficientParameterSchedule
public import Gap.Endpoint.LimitOrder

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff Topology

/-- A finite family of admissible actual obstacle responses for each
retained order. The parameters depend on the order only. -/
def HasCoefficientOrder (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) (Nmin : ℕ → ℕ) (K : NNReal) (j k : ℕ) : Prop :=
  ∃ hj : 0 < j,
    let P := coefficientOrderParameters K j
    let h := (I k).pair
    let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
    let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
    let z := baseMaskGraph (r.smooth k).2.1 hj
    let q i := actualAmplitudeResponse hn (p k) h.1.continuous (r.scale_pos k) (z i)
      (retainedMaskLabel i)
    let hr := mul_pos (half_pos P.ε_pos) (r.scale_pos k)
    ∃ N : ℕ, Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
      ∃ up un : ℕ → RoundDomain (I k).dim,
        (∀ i < N, PairedObstacleEquations hn (p k) h (r.s k) P.ε (q i) (up i) (un i)) ∧
        (∀ i < N, (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (q i-up i) x) ∧
          (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) h (r.s k) P.ε (-q i-un i) x) ∧
          (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) h.1.continuous (r.s k) (q i) x| ≤
            baseMaskPointwiseBound j)) ∧
        let H i := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) N) up un i
        (∑ i : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
          (amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2)
          ≤ coefficientGraphError K j

/-- Every fixed finite truncation of the common schedule is valid
on all sufficiently late physical inputs. -/
theorem selected_coefficient_orders_eventually (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (Nmin : ℕ → ℕ)
    {K : NNReal} (hK : LipschitzWith K dyadicAmplitudeCutoff) (J : ℕ) :
    ∀ᶠ k in atTop, ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrder I r p Nmin K j k := by
  apply (Finset.Icc 1 J).eventually_all.mpr
  intro j hj
  have hj₀ : 0 < j := (Finset.mem_Icc.mp hj).1
  exact (selected_coefficient_graphs_at_order I r p Nmin hK hj₀).mono fun k hk => ⟨hj₀,hk⟩

/-- Fix the finite truncation first, then take a sufficiently late input
for all its physical coefficient witnesses, the prescribed time
horizon, and the extra eventual physical constraints. -/
theorem coefficient_family_diagonal (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (Nmin : ℕ → ℕ)
    {K : NNReal} (hK : LipschitzWith K dyadicAmplitudeCutoff)
    (s₀ T : ℕ → ℝ) (hSmall : Tendsto s₀ atTop (𝓝 0)) (hT : ∀ J, 0 < T J)
    (ready : ℕ → ℕ → Prop) (hReady : ∀ J, ∀ᶠ k in atTop, ready J k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ α : ℕ → ℝ, ∀ J,
      0 < α J ∧ α J ≤ 1 ∧ α J/T J ≤ 1/(J+1:ℝ) ∧ s₀ (σ J)/α J ≤ 1/(J+1:ℝ) ∧
      ready J (σ J) ∧ ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrder I r p Nmin K j (σ J) := by
  exact select_retained_amplitude_diagonal s₀ T
    (fun J k => ready J k ∧ ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrder I r p Nmin K j k)
    hSmall hT (fun J => (hReady J).and (selected_coefficient_orders_eventually I r p Nmin hK J))

end YauGap.Endpoint
