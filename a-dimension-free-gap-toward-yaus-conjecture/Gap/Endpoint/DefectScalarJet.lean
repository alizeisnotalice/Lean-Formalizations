module

public import Gap.Endpoint.DefectCutoffExterior
public import Gap.Angular.WeakSmoothComposition

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- The three true weak first-order factors in the exceptional-center
scalar test. Differentiating the amplitude and the moving cutoff gives
exactly the two terms in (P:23)–(P:24). -/
theorem actual_defect_scalar_jet (F : RoundDomain n) {f p : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)
    {χ Φ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hΦ : ContDiff ℝ ∞ Φ) :
    VolumeHOne (fun x => Φ (f x)*weakProfile F χ x*p x)
      (fun x => Φ (f x) • defectCutoffGradient χ F p x +
        (deriv Φ (f x)*weakProfile F χ x*p x) • gradS f x) := by
  have hχP := volumeHOne_mul_smooth (roundVolumeHOne_capped_comp F hχ hχc) hp
  have hTest := volumeHOne_mul_smooth hχP (hΦ.comp hf)
  have hChain : gradS (Φ ∘ f) = fun x => deriv Φ (f x) • gradS f x :=
    round_gradient_chain (hf.differentiable (by simp)) (hΦ.differentiable (by simp))
  apply volumeHOne_congr_ae hTest
  · exact Eventually.of_forall fun x => by
      change weakProfile F χ x*p x*Φ (f x)=_
      ring
  · exact Eventually.of_forall fun x => by
      change Φ (f x) • defectCutoffGradient χ F p x+
        (weakProfile F χ x*p x) • gradS (Φ ∘ f) x = _
      rw [hChain,smul_smul]
      congr 2
      ring

end YauGap.Endpoint
