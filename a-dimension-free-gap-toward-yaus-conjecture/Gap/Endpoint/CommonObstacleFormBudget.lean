module

public import Gap.Endpoint.CommonOrderedObstacles
public import Gap.Moving.SingleWeightObstacle
public import Gap.Endpoint.BaseMaskFamily

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Recovery InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}

/-- The unique actual Bellman response has all four physical budgets
required in the common (M:6) gradient line. The bounds therefore
apply to the very obstacles already used in the coefficient family. -/
theorem common_obstacle_W1_form_bounds (hs : 0 < s) (O : CommonObstacle hn p pair s)
    (hε : O.ε ≤ 1) (y qX : RoundDomain n)
    (hQX : weightedH2Value p qX = weightedH2X p pair.1.continuous s O.q)
    {K : ℝ} (hK : amplitudePredecessorBudget p pair s y O.q qX ≤ K) :
    0 ≤ K ∧ ‖weightedH2Value p O.q‖^2 ≤ K ∧
      (∫ x,⟪A x (roundH2Gradient O.u x),roundH2Gradient O.u x⟫_ℝ ∂weighted ρ) ≤ 9*K ∧
      ⟪weightedH2Value p y,weightedH2L p A pair.2.1.continuous y⟫_ℝ +
        ⟪weightedH2Value p O.q,weightedH2L p A pair.2.1.continuous O.q⟫_ℝ ≤ K ∧
      s*‖roundH2Gradient y‖^2 ≤ K := by
  have he : singleWeightEnergy p pair s O.q qX y = amplitudePredecessorBudget p pair s y O.q qX := by
    simp only [singleWeightEnergy,amplitudePredecessorBudget,physicalGraphEnergy]
  obtain ⟨hK₀,hV,hY,hLo,u,hu,_,_,hEu⟩ :=
    single_weight_obstacle hn p pair hs O.ε_pos hε O.q qX y hQX (he.trans_le hK)
  obtain ⟨w,_,hUniq⟩ := existsUnique_roundObstacle hn p pair hs O.ε_pos
    (weightedH2Value p (intrinsicHeatAverageGraph hn p pair (O.ε^2) O.q)) O.q
  have huEq : O.u=u := (hUniq O.u O.obstacle_eq).trans (hUniq u hu).symm
  exact ⟨hK₀,hV,huEq.symm ▸ hEu,hLo,hY⟩

/-- Applying the same scalar sign to the three consecutive responses
keeps the exact six physical costs in the common budget. -/
theorem amplitude_predecessor_budget_neg (y q qX : RoundDomain n) :
    amplitudePredecessorBudget p pair s (-y) (-q) (-qX) =
      amplitudePredecessorBudget p pair s y q qX := by
  simp only [amplitudePredecessorBudget,physicalGraphEnergy,map_neg,norm_neg,inner_neg_neg]

/-- Each sign of the actual R157 dyadic family meets the common weight
input with the original predecessor and second response. The choice
of approximation order and its tolerances precede this input. -/
theorem actual_signed_common_obstacle_budget (hs : 0 < s)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {j : ℕ} (hj : 0 < j)
    (l : ℕ) {ε θ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ)
    (up un : RoundDomain n)
    (hEq : PairedObstacleEquations hn p pair s ε
      (actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)) up un)
    (hAbs : ∀ᵐ x ∂weighted ρ, |weightedH2Value p
      (actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)) x|
        ≤ baseMaskPointwiseBound j)
    (b : Bool) :
    let z := baseMaskGraph ha hj l
    let q := actualAmplitudeResponse hn p pair.1.continuous hs z (retainedMaskLabel l)
    let y := actualAmplitudePredecessor hn p pair.1.continuous hs z (retainedMaskLabel l)
    let qX := actualAmplitudeSecondResponse hn p pair.1.continuous hs z (retainedMaskLabel l)
    let O := signedCommonObstacle hn p pair hε hθ (baseMaskPointwiseBound_nonneg j) q up un hAbs hEq b
    let Y := if b then y else -y
    let K := amplitudePredecessorBudget p pair s y q qX
    weightedH2Value p O.q = weightedH2X p pair.1.continuous s Y ∧
      0 ≤ K ∧ ‖weightedH2Value p O.q‖^2 ≤ K ∧
      (∫ x,⟪A x (roundH2Gradient O.u x),roundH2Gradient O.u x⟫_ℝ ∂weighted ρ) ≤ 9*K ∧
      ⟪weightedH2Value p Y,weightedH2L p A pair.2.1.continuous Y⟫_ℝ +
        ⟪weightedH2Value p O.q,weightedH2L p A pair.2.1.continuous O.q⟫_ℝ ≤ K ∧
      s*‖roundH2Gradient Y‖^2 ≤ K := by
  dsimp only
  let z := baseMaskGraph ha hj l
  let q := actualAmplitudeResponse hn p pair.1.continuous hs z (retainedMaskLabel l)
  let y := actualAmplitudePredecessor hn p pair.1.continuous hs z (retainedMaskLabel l)
  let qX := actualAmplitudeSecondResponse hn p pair.1.continuous hs z (retainedMaskLabel l)
  have hY : weightedH2Value p q = weightedH2X p pair.1.continuous s y :=
    (actualAmplitudeResponse_eq_X_predecessor hn p pair.1.continuous hs z (retainedMaskLabel l)).symm
  have hQ : weightedH2Value p qX = weightedH2X p pair.1.continuous s q :=
    actualAmplitudeSecondResponse_value hn p pair.1.continuous hs z (retainedMaskLabel l)
  cases b
  · let O := signedCommonObstacle hn p pair hε hθ (baseMaskPointwiseBound_nonneg j) q up un hAbs hEq false
    have hO : O.q = -q := rfl
    refine ⟨?_,?_⟩
    · change weightedH2Value p O.q = weightedH2X p pair.1.continuous s (-y)
      rw [hO,map_neg,map_neg,hY]
    · apply common_obstacle_W1_form_bounds hs O hε₁ (-y) (-qX)
      · rw [hO,map_neg,map_neg,hQ]
      · rw [hO,amplitude_predecessor_budget_neg]
  · let O := signedCommonObstacle hn p pair hε hθ (baseMaskPointwiseBound_nonneg j) q up un hAbs hEq true
    exact ⟨hY,common_obstacle_W1_form_bounds hs O hε₁ y qX hQ le_rfl⟩

end YauGap.Endpoint
