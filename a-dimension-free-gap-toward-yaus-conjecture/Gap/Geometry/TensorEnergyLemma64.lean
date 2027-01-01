module

public import Gap.Geometry.RankThreeA14
public import Gap.Geometry.TensorHeatDivergence
public import Gap.Recovery.VectorPrimitiveDual

/-! # Lemma 6.4 for the genuine tensor and covariant divergence and curl -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Paper

open Geometry Recovery

variable {n : ℕ}

theorem lemma_6_4
    (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    let Q := fun r : ℝ => tensorRotationHeat hn (Real.toNNReal r) V
    (roundTensorPair n V V - roundTensorPair n V (Q t) ≤
      4 * ∫ r in 0..t/2, (∫ x, roundTensorHalfCurlSq (Q r) x ∂round n) +
        (∫ x, ‖divTensor (Q r) x‖^2 ∂round n)) ∧
    (∃ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y ∧ TangentRankThree Y ∧
      (∫ x, ‖Y x‖^2 ∂round n) ≤ t/2 ∧ (∫ x, rankThreeGradientSq Y x ∂round n) ≤ 1/2 ∧
      roundRankThreePair n (roundCurlRankThree V) Y =
        Real.sqrt (∫ r in 0..t/2, ∫ x, 2*roundTensorHalfCurlSq (Q r) x ∂round n)) ∧
    (∀ C ≥ (0 : ℝ), (∀ Z : Amb n → Amb n, ContDiff ℝ ∞ Z →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Z x,x⟫_ℝ = 0) →
      (roundVectorPair n (divTensor V) Z)^2 ≤ C*
        (∫ x, (t/2)⁻¹*‖Z x‖^2+hsSq (covD Z x) ∂round n)) →
      (∫ r in 0..t/2, ∫ x, ‖divTensor (Q r) x‖^2 ∂round n) ≤ (3/2)*C) := by
  dsimp only
  refine ⟨round_tensor_heat_dissipation hn hV hTan hSym ht,
    round_tensor_curl_actual_dual hn ht hV,?_⟩
  intro C hC hD
  have h := actual_vector_integrated_heat_dual hn (by positivity : 0 < t/2) hC
    (contDiff_divTensor hV) (fun x hx => divTensor_tangent hn V hx) hD
  have he (r : ℝ) :
      (∫ x, ‖vectorRotationHeat hn (Real.toNNReal r) (divTensor V) x‖^2 ∂round n) =
      ∫ x, ‖divTensor (tensorRotationHeat hn (Real.toNNReal r) V) x‖^2 ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [divTensor_rotationHeat hn _ hV]
  simp_rw [he] at h
  exact h

end YauGap.Paper
