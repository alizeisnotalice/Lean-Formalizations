module

public import Gap.Geometry.CurlAdjointVolume
public import Gap.Angular.LocalCurlHeatPair
public import Gap.Angular.LocalHeatSourceIdentity

/-! # The local corrected tensor realized in actual volume duality -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_vector_div_pair_volume_bound (hn : 0 < n) {R : Amb n → Amb n} {W : Amb n → End n}
    (hR : ContDiff ℝ ∞ R) (hW : ContDiff ℝ ∞ W)
    (hTR : ∀ x, ‖x‖ = Real.sqrt n → ⟪R x,x⟫_ℝ = 0)
    (hTW : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    |roundVectorPair n R (divTensor W)| ≤
      Real.sqrt (∫ x, hsSq (covD R x) ∂round n) * Real.sqrt (∫ x, hsSq (W x) ∂round n) := by
  have hS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪W x u,v⟫_ℝ = ⟪u,W x v⟫_ℝ := (real_inner_comm _ _).trans (hSym x hx v u)
  have hG := divTensor_green hn hW hR hTR (fun x hx => (hTW x hx).2) (fun x hx => (hTW x hx).1) hS
  rw [roundVectorPair_comm R (divTensor W)]
  change |(∫ x, ⟪divTensor W x,R x⟫_ℝ ∂round n)| ≤ _
  rw [← abs_neg (∫ x, ⟪divTensor W x,R x⟫_ℝ ∂round n),← hG,mul_comm]
  have hWc : Integrable (fun x => ‖tensorCoordinates (W x)‖^2) (round n) :=
    round_integrable_of_continuous (continuous_hsSq.comp hW.continuous)
  have hRc : Integrable (fun x => ‖tensorCoordinates (covD R x)‖^2) (round n) :=
    round_integrable_of_continuous (continuous_hsSq.comp (contDiff_covD hR).continuous)
  exact integral_inner_abs_le_norm_factors hWc hRc

/-- The three literal terms of (M:17), after moving each integral
heat operator to its source. -/
def LocalTensorPairedSources (Z : Amb n → End n) (F : Amb n → RankThree n)
    (R : Amb n → Amb n) (K : Amb n → End n) : Prop :=
  ∀ W : Amb n → End n, ContDiff ℝ ∞ W → TangentRoundTensor W →
    (∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) →
    roundTensorPair n Z W =
      (1/2)*roundRankThreePair n F (roundCurlRankThree W) -
        roundVectorPair n R (divTensor W) + roundTensorPair n K W

theorem localTensorPairedSources_mass (hn : 0 < n)
    {Z : Amb n → End n} {F : Amb n → RankThree n} {R : Amb n → Amb n} {K : Amb n → End n}
    (hZ : ContDiff ℝ ∞ Z) (hF : ContDiff ℝ ∞ F) (hR : ContDiff ℝ ∞ R) (hK : Continuous K)
    (hTZ : TangentRoundTensor Z)
    (hSZ : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,Z x v⟫_ℝ = ⟪v,Z x u⟫_ℝ)
    (hTR : ∀ x, ‖x‖ = Real.sqrt n → ⟪R x,x⟫_ℝ = 0)
    (h : LocalTensorPairedSources Z F R K) :
    (∫ x, hsSq (Z x) ∂round n) ≤ 4 * ((∫ x, ‖F x‖^2 ∂round n) +
      (∫ x, rankThreeLieEnergy F x ∂round n) + (∫ x, hsSq (covD R x) ∂round n) +
      (∫ x, hsSq (K x) ∂round n)) := by
  let B := ∫ x, hsSq (Z x) ∂round n
  let V := ∫ x, ‖F x‖^2 ∂round n
  let E := ∫ x, rankThreeLieEnergy F x ∂round n
  let D := ∫ x, hsSq (covD R x) ∂round n
  let G := ∫ x, hsSq (K x) ∂round n
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := integral_nonneg fun x => by unfold rankThreeLieEnergy; positivity
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hC := round_curl_pair_volume_bound hn hF hZ hTZ hSZ
  have hR' := round_vector_div_pair_volume_bound hn hR hZ hTR hTZ hSZ
  have hK' : |roundTensorPair n K Z| ≤ Real.sqrt G*Real.sqrt B :=
    integral_inner_abs_le_norm_factors
      (round_integrable_of_continuous (continuous_hsSq.comp hK))
      (round_integrable_of_continuous (continuous_hsSq.comp hZ.continuous))
  have hZ' : roundTensorPair n Z Z = B := by
    simp only [roundTensorPair,real_inner_self_eq_norm_sq,hsSq,B]
  have hPair := h Z hZ hTZ hSZ
  have hEst : B ≤ ((1/2)*Real.sqrt V+Real.sqrt E+Real.sqrt D+Real.sqrt G)*Real.sqrt B := by
    rw [hZ'] at hPair
    change |roundRankThreePair n F (roundCurlRankThree Z)| ≤
      (Real.sqrt V+2*Real.sqrt E)*Real.sqrt B at hC
    change |roundVectorPair n R (divTensor Z)| ≤ Real.sqrt D*Real.sqrt B at hR'
    have h₁ := (le_abs_self _).trans hC
    have h₂ := (neg_le_abs _).trans hR'
    have h₃ := (le_abs_self _).trans hK'
    linarith only [hPair,h₁,h₂,h₃]
  change B ≤ 4*(V+E+D+G)
  by_cases hB₀ : B = 0
  · rw [hB₀]
    positivity
  · have hBp : 0 < Real.sqrt B := Real.sqrt_pos.2 (lt_of_le_of_ne hB (Ne.symm hB₀))
    have hL : Real.sqrt B ≤ (1/2)*Real.sqrt V+Real.sqrt E+Real.sqrt D+Real.sqrt G := by
      apply le_of_mul_le_mul_right _ hBp
      rwa [← pow_two,Real.sq_sqrt hB]
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg B) hL 2
    rw [Real.sq_sqrt hB] at hSq
    nlinarith only [hSq,Real.sq_sqrt hV,Real.sq_sqrt hE,Real.sq_sqrt hD,Real.sq_sqrt hG,
      sq_nonneg (Real.sqrt V/2-Real.sqrt E),sq_nonneg (Real.sqrt V/2-Real.sqrt D),
      sq_nonneg (Real.sqrt V/2-Real.sqrt G),sq_nonneg (Real.sqrt E-Real.sqrt D),
      sq_nonneg (Real.sqrt E-Real.sqrt G),sq_nonneg (Real.sqrt D-Real.sqrt G),hV]

end YauGap.Geometry
