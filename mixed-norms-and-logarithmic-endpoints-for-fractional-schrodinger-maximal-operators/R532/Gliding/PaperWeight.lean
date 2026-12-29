module
public import R532.Gliding.Weights
@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical Topology ENNReal NNReal
noncomputable section

/-- The gliding conclusion for the actual Bessel and iterated-log symbols,
with the input being the original real small-Schwartz stage condition. -/
theorem actual_gliding_paper_weights (p:ℕ → ℝ≥0∞)(hp:∀j,1 ≤ p j)
    (s γ κ τ α:ℝ)(c:ℝ≥0∞)
    (h:glideInputHypothesis (glidePaperInputs p hp s γ κ τ) α c)
    (hc:0<c)(hc₁:c ≤ 1):
    ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∀j:ℕ,∃g:GlideWeightedSpace (glidePaperInputs p hp s γ κ τ) j,
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol s γ κ τ)
          (f:TemperedDistribution ℝ ℂ)=(g:TemperedDistribution ℝ ℂ)) ∧
      ∀ᵐ x∂volume,GlideDiverges α f x:=by
  have H:=actual_gliding_lemma51 (glidePaperInputs p hp s γ κ τ) α c h hc hc₁
  exact H
end
end R532
