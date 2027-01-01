module

public import Gap.Selection.RotationTensorStabilizer
public import Gap.Selection.RotationTensorLocalizedJetBound
public import Gap.Selection.RankThreeLocalizedJetBound
public import Gap.Geometry.RankThreeStabilizer

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem rankThreeScaledCutJet_covariant {V : Amb n → RankThree n} (hn : 0 < n)
    (hV : ContDiff ℝ ∞ V) (hTV : TangentRankThree V) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (χ : Amb n → ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let E := (χ x)^2*(rankThreeGradientSq V x+t⁻¹*‖V x‖^2)
    E ≤ ‖rankThreeScaledCutJet t χ V x‖^2 ∧ ‖rankThreeScaledCutJet t χ V x‖^2 ≤ 10*E := by
  dsimp only
  rw [rankThreeScaledCutJet_normSq ht.le,rankThreeJet_normSq]
  have hLower := rankThreeGradientSq_le_lieEnergy hn hV hTV hx
  have hUpper := rankThreeLieEnergy_upper hn hV hTV hx
  have hp : 1 ≤ t⁻¹ := (by simpa only [one_div] using (one_le_div ht).2 ht₁)
  have hG : 0 ≤ rankThreeGradientSq V x := by
    unfold rankThreeGradientSq
    positivity
  refine ⟨mul_le_mul_of_nonneg_left (add_le_add_left hLower _) (sq_nonneg _),?_⟩
  calc
    _ ≤ (χ x)^2*(10*(rankThreeGradientSq V x+t⁻¹*‖V x‖^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hUpper,hG,mul_le_mul_of_nonneg_right hp (sq_nonneg (‖V x‖))])
        (sq_nonneg _)
    _ = _ := by ring

theorem tensorScaledCutJet_covariant {V : Amb n → End n} (hn : 0 < n)
    (hV : ContDiff ℝ ∞ V) (hTV : TangentRoundTensor V) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (χ : Amb n → ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let E := (χ x)^2*(tensorGradientSq V x+t⁻¹*hsSq (V x))
    E ≤ ‖tensorScaledCutJet t χ V x‖^2 ∧ ‖tensorScaledCutJet t χ V x‖^2 ≤ 5*E := by
  dsimp only
  rw [tensorScaledCutJet_normSq ht.le,rotationTensorJet_normSq,← hsSq]
  have hLower := tensorGradientSq_le_lieEnergy hn hV hTV hx
  have hUpper := tensorLieEnergy_upper_tangent hn hV hTV hx
  have hp : 1 ≤ t⁻¹ := (by simpa only [one_div] using (one_le_div ht).2 ht₁)
  have hG : 0 ≤ tensorGradientSq V x := by
    unfold tensorGradientSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV₀ : 0 ≤ hsSq (V x) := sq_nonneg _
  refine ⟨mul_le_mul_of_nonneg_left (add_le_add_left hLower _) (sq_nonneg _),?_⟩
  calc
    _ ≤ (χ x)^2*(5*(tensorGradientSq V x+t⁻¹*hsSq (V x))) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hUpper,hG,mul_le_mul_of_nonneg_right hp hV₀])
        (sq_nonneg _)
    _ = _ := by ring

end YauGap.Selection
