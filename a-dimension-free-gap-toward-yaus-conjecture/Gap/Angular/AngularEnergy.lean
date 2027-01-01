module

public import Gap.Angular.TensorCoordinates
public import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory

@[expose] public section

namespace YauGap

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Real Hermitian pairing, used for both the real and complex charges. -/
noncomputable def realPartPair (𝕜 : Type*) [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (u v : H) : ℝ :=
  RCLike.re (inner 𝕜 u v)

theorem realPartPair_comm (u v : H) :
    realPartPair 𝕜 u v = realPartPair 𝕜 v u := by
  unfold realPartPair
  rw [← inner_conj_symm u v, RCLike.conj_re]

theorem realPartPair_add_left (u v w : H) :
    realPartPair 𝕜 (u + v) w = realPartPair 𝕜 u w + realPartPair 𝕜 v w := by
  simp [realPartPair, inner_add_left]

theorem realPartPair_add_right (u v w : H) :
    realPartPair 𝕜 u (v + w) = realPartPair 𝕜 u v + realPartPair 𝕜 u w := by
  simp [realPartPair, inner_add_right]

theorem realPartPair_sub_right (u v w : H) :
    realPartPair 𝕜 u (v - w) = realPartPair 𝕜 u v - realPartPair 𝕜 u w := by
  simp [realPartPair, inner_sub_right]

variable {S T : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]

/-- The scalar minus tensor pairing that defines the angular quadratic form. -/
noncomputable def angularQuadratic (P : S →L[𝕜] S) (Q : T →L[𝕜] T) (f : S) (normalStress : T) : ℝ :=
  realPartPair 𝕜 f (P f) - realPartPair 𝕜 normalStress (Q normalStress)

theorem angularQuadratic_correctedPairing
    (P : S →L[𝕜] S) (Q : T →L[𝕜] T) (f : S) (hessian normalStress : T)
    (massTerm volumeGrad intrinsic : ℝ)
    (hBochner : realPartPair 𝕜 hessian (Q hessian) =
      realPartPair 𝕜 f (P f) - massTerm - volumeGrad)
    (hCross : realPartPair 𝕜 normalStress (Q hessian) =
      -realPartPair 𝕜 f (P f) + massTerm + intrinsic)
    (hSym : realPartPair 𝕜 hessian (Q normalStress) = realPartPair 𝕜 normalStress (Q hessian)) :
    realPartPair 𝕜 (hessian + normalStress) (Q (hessian + normalStress)) =
      -angularQuadratic P Q f normalStress + massTerm - volumeGrad + 2 * intrinsic := by
  rw [map_add, realPartPair_add_left, realPartPair_add_right, realPartPair_add_right,
    hSym, hBochner, hCross]
  unfold angularQuadratic
  ring

/-- Subtracting the time zero identity from the heated corrected pairing
yields the signed angular identity. It applies to the actual scalar,
tensor and gradient `L²` spaces over the same probability volume.
The integrated Bochner formula, cross integration by parts and potential
identities are explicit hypotheses of this assembly lemma. -/
theorem angularEnergyIdentity_of_pairings
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {ω : Measure X} [IsProbabilityMeasure ω]
    (P : Lp 𝕜 2 ω →L[𝕜] Lp 𝕜 2 ω) (Q : Lp T 2 ω →L[𝕜] Lp T 2 ω)
    (f : Lp 𝕜 2 ω) (hessian normalStress : Lp T 2 ω) (du du_t : Lp V 2 ω)
    (τmeanSq t E0 Et EJ Jcharge : ℝ)
    (hBochner0 : realPartPair 𝕜 hessian hessian =
      realPartPair 𝕜 f f - τmeanSq - realPartPair 𝕜 du du)
    (hBochnerT : realPartPair 𝕜 hessian (Q hessian) =
      realPartPair 𝕜 f (P f) - τmeanSq - realPartPair 𝕜 du du_t)
    (hCross0 : realPartPair 𝕜 normalStress hessian = -realPartPair 𝕜 f f + τmeanSq + E0)
    (hCrossT : realPartPair 𝕜 normalStress (Q hessian) = -realPartPair 𝕜 f (P f) + τmeanSq + Et)
    (hSym : realPartPair 𝕜 hessian (Q normalStress) = realPartPair 𝕜 normalStress (Q hessian))
    (hDerivative : realPartPair 𝕜 du (du - du_t) = Jcharge - t * τmeanSq)
    (hEnergy : E0 - Et = EJ) :
    angularQuadratic P Q f normalStress =
      (realPartPair 𝕜 f f - realPartPair 𝕜 normalStress normalStress) +
      realPartPair 𝕜 (hessian + normalStress) ((hessian + normalStress) - Q (hessian + normalStress)) -
      2 * EJ + Jcharge - t * τmeanSq := by
  have hT := angularQuadratic_correctedPairing P Q f hessian normalStress τmeanSq
    (realPartPair 𝕜 du du_t) Et hBochnerT hCrossT hSym
  have h0 := angularQuadratic_correctedPairing (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 ω))
    (ContinuousLinearMap.id 𝕜 (Lp T 2 ω)) f hessian normalStress τmeanSq
    (realPartPair 𝕜 du du) E0 hBochner0 hCross0 (realPartPair_comm _ _)
  simp only [angularQuadratic, ContinuousLinearMap.id_apply] at h0
  rw [realPartPair_sub_right] at hDerivative ⊢
  linarith only [hT, h0, hDerivative, hEnergy]

end YauGap
