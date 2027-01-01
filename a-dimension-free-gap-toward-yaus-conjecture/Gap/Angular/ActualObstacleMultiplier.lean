module

public import Gap.Angular.WeakWeightMultiplier
public import Gap.Moving.ActualMovingTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem actual_obstacle_weight_multiplier (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hXq : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let dW := obstacleWeightedGrad b p u
    let W := obstacleWeight b (weightedH2Value p u)
    (∫ x, (η x)^2*‖dW x‖^2 ∂round n) ≤
      (16*M^4/(ε*s))*(∫ x,W x*(η x)^2 ∂weighted ρ) + 4*M^8*(∫ x, ‖gradS η x‖^2 ∂round n) := by
  let τ := weighted ρ
  let μ := round n
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let U := roundH2Value u
  let Φ := cappedQuartic b (M+1)
  let C := (8*M/ε)*M^3
  have habs := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hba := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hV : weightedH2Value p u =ᵐ[μ] U := habs (p.volumeToWeighted_ae U)
  have huM₀ : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have huM : ∀ᵐ x ∂μ, U x ≤ M := by
    filter_upwards [habs huM₀,hV] with x hx hv
    exact hv ▸ hx
  have hPow₄ : ∀ᵐ x ∂μ, 0 ≤ max (U x-b) 0 ∧ max (U x-b) 0 ≤ M := by
    filter_upwards [huM] with x hx
    exact ⟨le_max_right _ _,max_le (by linarith only [hx,hb]) hM⟩
  have hJet : ∀ᵐ x ∂μ, Φ (U x) = posPow 4 (U x-b) ∧
      deriv Φ (U x) = 4 * posPow 3 (U x-b) ∧
      deriv (deriv Φ) (U x) = 12 * posPow 2 (U x-b) := by
    filter_upwards [huM] with x hx
    exact cappedQuartic_jet_eq (show U x < M+1 by linarith only [hx])
  have hB : ∀ᵐ x ∂μ, 0 ≤ Φ (U x) ∧ Φ (U x) ≤ M^4 := by
    filter_upwards [hJet,hPow₄] with x hx hy
    rw [hx.1]
    exact ⟨pow_nonneg hy.1 4,pow_le_pow_left₀ hy.1 hy.2 4⟩
  have hW : (fun x ↦ Φ (U x)) =ᵐ[μ] W := by
    filter_upwards [hJet,hV] with x hx hy
    change Φ (U x) = posPow 4 (weightedH2Value p u x-b)
    rw [hx.1,hy]
  have hdW : (fun x ↦ deriv Φ (U x) • roundH2Gradient u x) =ᵐ[μ] dW := by
    filter_upwards [hJet,hV] with x hx hy
    change deriv Φ (U x) • roundH2Gradient u x =
      (4*posPow 3 (weightedH2Value p u x-b)) • roundH2Gradient u x
    rw [hx.2.1,hy]
  have hLap : roundComposedWeakLaplacian u Φ =ᵐ[μ] obstacleRoundExpression b u := by
    filter_upwards [hJet] with x hx
    change deriv Φ (U x)*roundH2D n u x - deriv (deriv Φ) (U x)*‖roundH2Gradient u x‖^2 =
      obstacleRoundExpression b u x
    rw [hx.2.1,hx.2.2]
    rfl
  have hX := obstacle_volume_expression_upper p h hs.le hε hε₁ hb hM u q hq hXq hu
  have hP : ∀ᵐ x ∂μ, s*roundComposedWeakLaplacian u Φ x ≤ C*ρ x := by
    filter_upwards [habs hX,hLap,obstacleVolumeExpression_ae_round b s p h u,
      round_support n,hPow₄,hV] with x hxx hx₀ hxe hxR hxm hxV
    have hρ := (h.2.2.2 x hxR).1
    have hVal : (W x)^(3/4 : ℝ) = (max (U x-b) 0)^3 := by
      change (posPow 4 (weightedH2Value p u x-b))^(3/4 : ℝ) = _
      rw [hxV]
      change ((max (U x-b) 0)^4)^(3/4 : ℝ) = _
      rw [← Real.rpow_natCast,← Real.rpow_mul hxm.1]
      norm_num
    change obstacleVolumeExpression b s p h u x ≤ (8*M/ε)*(W x)^(3/4 : ℝ) at hxx
    rw [hxe,hVal] at hxx
    have hxC := hxx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxm.1 hxm.2 3)
      (by positivity : 0 ≤ 8*M/ε))
    have he := mul_le_mul_of_nonneg_right hxC hρ.le
    rw [hx₀]
    convert he using 1
    field_simp [hρ.ne']
  have he := round_weak_weighted_multiplier hn h u (cappedQuartic_contDiff b (M+1))
    (cappedQuartic_support b (M+1)) hs hη hB hP
  change (∫ x,(η x)^2*‖deriv Φ (U x) • roundH2Gradient u x‖^2 ∂μ) ≤
    (2*C/s)*(∫ x, Φ (U x)*(η x)^2 ∂τ)+4*(M^4)^2*(∫ x, ‖gradS η x‖^2 ∂μ) at he
  have he₀ : (∫ x,(η x)^2*‖deriv Φ (U x) • roundH2Gradient u x‖^2 ∂μ) =
      ∫ x,(η x)^2*‖dW x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hdW] with x hx
    change (η x)^2*‖deriv Φ (U x) • roundH2Gradient u x‖^2 = _
    rw [show deriv Φ (U x) • roundH2Gradient u x = dW x from hx]
  have he₁ : (∫ x,Φ (U x)*(η x)^2 ∂τ) = ∫ x,W x*(η x)^2 ∂τ := by
    apply integral_congr_ae
    filter_upwards [hba hW] with x hx
    change Φ (U x)*(η x)^2 = _
    rw [show Φ (U x) = W x from hx]
  rw [he₀,he₁] at he
  refine he.trans_eq ?_
  unfold C
  ring

end YauGap.Geometry
