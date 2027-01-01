module

public import Gap.Recovery.ActualTraceDetection
public import Gap.Recovery.ActualDetectorLower

/-! # Actual signed transport and detector bound for one recovery input -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

/-- The detected charge mass after the upper and lower tensor traces are
paired. The assigned scalar potential is the physical round heat
primitive. Every exceptional term remains in the actual starting law. -/
theorem actual_charge_detection_balance (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A)
    {f b g ψ : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
    (hψBounds : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    {s l a c : ℝ} (hs : 0 < s) (hl : 0 < l) (ha : 0 < a) (hc : 0 ≤ c)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x*b x = -s*lapS f x)
    (hLocal : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ψ x ≠ 0 → b x = g x)
    (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    (hDom : ENNReal.ofReal c • μ ≤
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0)) + ε) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        U x = s⁻¹*Endpoint.roundHeatPrimitive n l (fun y => ρ y*g y) x) ∧
      let S := tensorRotationHeat hn (Real.toNNReal l) (normalChargeTensor ρ A g)
      let Z := correctedTensor ρ A s f b
      let R := correctedTensor ρ A s U g - S
      let bad := {x : Amb n | ψ x ≠ 1 ∨ a < ‖gradS (f-U) x‖}
      c*μ.real Set.univ ≤
        2*s*a*(∫ x,‖gradS ψ x‖ ∂round n) + (∫ x,ψ x*(‖Z x‖+‖R x‖) ∂round n) +
          c*(∫⁻ y,∫⁻ x in bad,ENNReal.ofReal (kernel n l y x) ∂round n ∂μ).toReal +
          ε.real Set.univ + ∫ y, max (-g y) 0 ∂weighted ρ := by
  obtain ⟨U,hU,hRep,hUpper⟩ := actual_round_charge_trace_detection hn h hf hb hg hψ
    (fun x hx => (hψBounds x hx).1) hs hl ha hCharge hLocal
  refine ⟨U,hU,hRep,?_⟩
  have hY := (contDiff_gradS (hf.sub hU)).continuous
  change Continuous (gradS (f-U)) at hY

  have hLower := actual_round_detector_lower hn hl ha hc h hg.continuous hY hψ.continuous hψBounds μ ε hμ hDom
  dsimp only at hUpper hLower ⊢
  linarith only [hUpper,hLower]

end YauGap.Recovery
