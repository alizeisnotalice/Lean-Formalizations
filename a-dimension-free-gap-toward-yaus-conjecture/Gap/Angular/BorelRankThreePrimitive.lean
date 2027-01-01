module
public import Gap.Selection.RankThreeBorelPrimitive

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne
variable {n : ℕ}

/-- Weak Borel trajectories therefore have genuinely measurable
cross-pairings against the heat primitive with any Borel time cap. -/
theorem rankThreePrimitive_pair_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (ht : ∀ r, 0 < t r) (Y Z : (r : R) → rankThreeSobolevSpace n (t r))
    (hY : ∀ W : SmoothRankThreeFields n, Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ))
    (hZ : ∀ W : SmoothRankThreeFields n, Measurable (fun r => ⟪Z r,rankThreeSobolevJet n (t r) W⟫_ℝ)) :
    Measurable (fun r ↦ ⟪Y r,rankThreeDistributionPrimitive hn (ht r) (hL r) (Z r)⟫_ℝ) := by
  let A := rankThreeSobolevSpace n 1
  letI : SecondCountableTopology (Lp (RankThreeValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (RankThreeValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let Y₁ (r : R) : A := ContinuousLinearMap.adjoint (rankThreeUnscale n (ht r)) (Y r)
  let Z₁ (r : R) : A := rankThreeRescale n (ht r) (rankThreeDistributionPrimitive hn (ht r) (hL r) (Z r))
  have hYm : Measurable Y₁ := by
    apply measurable_of_inner_dense (D := SmoothRankThreeFields n) (H := A)
      (rankThreeSobolevJet n 1) (rankThreeSobolevJet_dense n 1)
    intro W
    have hEq (r : R) : ⟪Y₁ r,rankThreeSobolevJet n 1 W⟫_ℝ = ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ := by
      unfold Y₁
      rw [ContinuousLinearMap.adjoint_inner_left,rankThreeUnscale_eq (ht r) W]
    simpa only [hEq] using hY W
  have hZm : Measurable Z₁ := rankThreePrimitive_rescaled_borel hn hLm hL ht Z hZ
  have hEq (r : R) : ⟪Y₁ r,Z₁ r⟫_ℝ = ⟪Y r,rankThreeDistributionPrimitive hn (ht r) (hL r) (Z r)⟫_ℝ := by
    unfold Y₁ Z₁
    rw [ContinuousLinearMap.adjoint_inner_left,rankThreeUnscale_rescale]
  simpa only [hEq] using hYm.inner (𝕜 := ℝ) hZm

end YauGap.Selection
