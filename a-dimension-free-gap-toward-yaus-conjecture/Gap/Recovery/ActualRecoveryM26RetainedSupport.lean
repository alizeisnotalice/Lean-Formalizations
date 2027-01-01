module

public import Gap.Endpoint.CommonRetainedBaseComponent
public import Gap.Endpoint.ScaledGlobalMajorant
public import Gap.Recovery.ActualRecoveryM26PhysicalBounds

@[expose] public noncomputable section

namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

/-- The literal larger recovery cutoff on the actual retained row provides
its pointwise amplitude/central-band support and its a.e. true common
weight and charge bounds, all at the fixed original order j. -/
theorem actual_recovery_eta_retained_support
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J i : ℕ}
    (hj : j ∈ Finset.Icc 2 J) (hi : i < O.N j)
    (b d : SmoothSphereTests n)
    (hab : weightedH2X p pair.1.continuous s (smoothGraphMap n ⟨a,ha⟩) =
      weightedH2Value p (smoothGraphMap n b))
    (hbd : weightedH2X p pair.1.continuous s (smoothGraphMap n b) =
      weightedH2Value p (smoothGraphMap n d))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
    {K : ℝ} (hK : 0 < K)
    (hPos : 0 < weighted ρ (O.retainedMarker j i
      (weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
         (smoothGraphMap n b) (smoothGraphMap n d))) K)) :
    let X := (O.physicalSources J i c hc hq).pruneZero
    let M := weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
      (smoothGraphMap n b) (smoothGraphMap n d))
    let ctx := O.retainedContext j i M X
    let η := fun t x => (recoveryEtaWindow K).value (ctx t x)
    Measurable (Function.uncurry η) ∧
    (∀ t x, η t x ∈ Icc (0:ℝ) 1) ∧
    (∀ t x, 0 < η t x → a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s X.scale t) ∧
    (∀ t, ∀ᵐ x ∂weighted ρ, 0 < η t x →
      c j*(3/16:ℝ)^4 ≤ X.weight x ∧ |(amplitudeLevel i)⁻¹*b.val x| ≤ 4*K) := by
  intro X M ctx η
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let z := (j,i,true)
  have hComp := O.retained_positive_component hj hi M K hPos c hc hq
  have hI : z ∈ X.indices := hComp.1
  have hThresh : (X.component z).b < 1/16 := hComp.2.1
  have hCoord : ∀ t x, ctx t x 2 = weightedH2Value p (X.component z).u x := hComp.2.2.2
  have hMajor := (actualAmplitudeMajorant_order hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
      (smoothGraphMap n b) (smoothGraphMap n d) hab hbd).1
  refine ⟨?_,fun t x => (recoveryEtaWindow K).value_between (ctx t x),?_,?_⟩
  · exact ((recoveryEtaWindow K).value_smooth.continuous.measurable).comp
      (O.retainedContext_measurable j i M X)
  · intro t x hP
    have ho := (recovery_windows_nested hK (ctx t x)).2.2.2 hP.ne'
    -- Read the exact two projected fields, without any representative replacement.
    have h0 : a x/amplitudeLevel i ∈ Ioo (1/2:ℝ) 3 := ho.1
    have h4 : X.scale t x/s ∈ Ioo (1/8:ℝ) 16 := ho.2.2.2.2
    refine ⟨⟨by linarith only [h0.1],by linarith only [h0.2]⟩,?_⟩
    exact ⟨(le_div_iff₀ hs).mp h4.1.le,(div_le_iff₀ hs).mp h4.2.le⟩
  · intro t
    filter_upwards [hMajor,weightedH2Value_smooth_ae p ha,
      weightedH2Value_smooth_ae p (SmoothSphereTests.smooth b)] with x hM hA hB hP
    have ho := (recovery_windows_nested hK (ctx t x)).2.2.2 hP.ne'
    have hU : (1/4:ℝ) < weightedH2Value p (X.component z).u x := by
      rw [← hCoord t x]
      exact ho.2.2.1
    have hWt := X.weight_ge_component hI x (by norm_num : (0:ℝ) ≤ 3/16)
      (by linarith only [hThresh,hU])
    have hCap : M x/amplitudeLevel i < 4*K := ho.2.2.2.1
    refine ⟨hWt,?_⟩
    have hL : |a x|+|b.val x| ≤ M x := by
      change weightedH2Value p (smoothGraphMap n ⟨a,ha⟩) x = a x at hA
      change weightedH2Value p (smoothGraphMap n b) x = b.val x at hB
      change |weightedH2Value p (smoothGraphMap n ⟨a,ha⟩) x| +
        |weightedH2Value p (smoothGraphMap n b) x| ≤ M x at hM
      rwa [hA,hB] at hM
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),mul_comm,← div_eq_mul_inv]
    exact ((div_le_div_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hL)
      (amplitudeLevel_pos i).le).trans hCap.le)

end YauGap.Recovery
