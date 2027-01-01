module

public import Gap.Angular.WeakHOneProduct
public import Gap.Moving.ObstacleVolumeGreen

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ}

/-- The original bounded Bellman quartic and its derivative on the weighted
domain have the actual common round Sobolev representative. -/
theorem obstacle_volumeHOne_actual (p : RoundDensityBounds ρ)
    (u : RoundDomain n) (b M : ℝ) (huM : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M) :
    VolumeHOne (obstacleWeight b (weightedH2Value p u)) (obstacleWeightedGrad b p u) := by
  let U := roundH2Value u
  let V := weightedH2Value p u
  let φ := cappedQuartic b (M+1)
  have hab : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V =ᵐ[round n] U := hab (p.volumeToWeighted_ae U)
  have hU : ∀ᵐ x ∂round n, U x < M+1 := by
    filter_upwards [hV, hab huM] with x hx hM
    change U x < M+1
    rw [← hx]
    linarith only [hM]
  have hJet := hU.mono fun _ hx ↦ cappedQuartic_jet_eq (b := b) hx
  apply volumeHOne_congr_ae (roundVolumeHOne_capped_comp u
    (cappedQuartic_contDiff b (M+1)) (cappedQuartic_support b (M+1)))
  · filter_upwards [hJet,hV] with x hj hEq
    change φ (U x) = posPow 4 (V x-b)
    rw [hEq]
    exact hj.1
  · filter_upwards [hJet,hV] with x hj hEq
    change deriv φ (U x) • roundH2Gradient u x = (4 * posPow 3 (V x-b)) • roundH2Gradient u x
    rw [hEq,hj.2.1]

end YauGap.Geometry
