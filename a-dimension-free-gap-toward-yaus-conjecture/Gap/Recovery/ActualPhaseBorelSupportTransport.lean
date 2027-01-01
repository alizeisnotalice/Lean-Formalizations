module
public import Gap.Recovery.ActualPhaseBorelSupportRep

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Preserve the originally stated AE-invariant functionals while
using a bounded, pointwise-supported Borel representative only inside
the proof. -/
theorem phase_borel_support_transport {m w G : X→ℝ} {a M b : ℝ}
    (hm : AEStronglyMeasurable m μ) (hw : Measurable w) (hG : Measurable G)
    (hM : 0≤M) (hmb : ∀ᵐ x ∂μ,|m x|≤M)
    (hms : ∀ᵐ x ∂μ,w x≤a→m x=0)
    (hGb : ∀ᵐ x ∂μ,a<w x→b≤G x)
    (F V : (X→ℝ)→ℝ)
    (hF : ∀ u,u=ᵐ[μ] m→F u=F m) (hV : ∀ u,u=ᵐ[μ] m→V u=V m)
    (h : ∀ u : X→ℝ,Measurable u→(∀ x,|u x|≤M)→
      (∀ x,u x≠0→a<w x ∧ b≤G x)→F u≤V u) : F m≤V m := by
  obtain ⟨u,hu,huEq,huB,huS⟩ := phase_borel_support_representative hm hw hG hM hmb hms hGb
  have hU := h u hu huB huS
  rw [hF u huEq,hV u huEq] at hU
  exact hU

end YauGap.Recovery
