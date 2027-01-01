module

public import Gap.Angular.ActualObstacleMultiplier
public import Gap.Angular.WeightedWeakCaccioppoli
public import Gap.Angular.WeakProductEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The weak second multiplier estimate in (W15) on the actual Bellman
solution and the actual bounded charge in the physical Laplace graph. -/
theorem actual_obstacle_second_multiplier (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hXq : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let W := obstacleWeight b (weightedH2Value p u)
    (∫ x, ((W x)*(η x))^2*‖roundH2Gradient q x‖^2 ∂round n) ≤
      (2*M^6/s+128*M^6/(ε*s))*(∫ x,W x*(η x)^2 ∂weighted ρ) +
        40*M^10*(∫ x, ‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let U := roundH2Value q
  let V := weightedH2Value p u
  let E := ∫ x, W x*(η x)^2 ∂τ
  let G := ∫ x, ‖gradS η x‖^2 ∂μ
  let J := ∫ x, (η x)^2*‖dW x‖^2 ∂μ
  have hab : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have huM : ∀ᵐ x ∂τ, V x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hWbound : ∀ᵐ x ∂τ, |W x| ≤ M^4 := huM.mono fun x hx ↦ by
    have hz : 0 ≤ max (V x-b) 0 := le_max_right _ _
    have hzz : max (V x-b) 0 ≤ M := max_le (by linarith only [hx,hb]) hM
    change |(max (V x-b) 0)^4| ≤ M^4
    rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_pow_left₀ hz hzz 4
  have hQ : ∀ᵐ x ∂μ, |U x| ≤ M := by
    filter_upwards [hab hq,hab (p.volumeToWeighted_ae U)] with x hqx hx
    rw [show weightedH2Value p q x = U x from hx] at hqx
    exact hqx
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huM
  let φ := W*η
  let dφ x := η x • dW x+W x • gradS η x
  have hφ : VolumeHOne φ dφ := volumeHOne_mul_smooth hW hη
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hηb : ∀ᵐ x ∂μ, |η x| ≤ B' := hB.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hφb : ∀ᵐ x ∂μ, |φ x| ≤ M^4*B' := by
    filter_upwards [hab hWbound,hηb] with x hx hy
    change |W x*η x| ≤ _
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (pow_nonneg hM _)
  have hSecond := round_caccioppoli_weighted_bounded_graph hn p h q hs hM hM hq hXq
    hφ (mul_nonneg (pow_nonneg hM 4) hB') hφb
  have hηh : VolumeHOne η (gradS η) := by
    refine ⟨memLp_roundSupport (round_support n) hη.continuous,
      memLp_roundSupport (round_support n) (contDiff_gradS hη).continuous,
      fun _ ↦ η,fun _ ↦ hη,?_,?_⟩
    · simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero] using
        (tendsto_const_nhds (x := (0:ℝ)))
    · simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] using
        (tendsto_const_nhds (x := (0:ℝ)))
  have hGrad := round_sobolev_product_grad_sq_le hW hηh (hab hWbound) hηb
    (Lp.aestronglyMeasurable U) hQ
  change (∫ x,(U x)^2*‖dφ x‖^2 ∂μ) ≤ M^2*(2*J+2*(M^4)^2*G) at hGrad
  have hFirst := actual_obstacle_weight_multiplier hn p h hs hε hε₁ hb hM u q hq hXq hu hη
  change J ≤ (16*M^4/(ε*s))*E+4*M^8*G at hFirst
  have hWterm : (∫ x,(φ x)^2 ∂τ) ≤ M^4*E := by
    have hηI : Integrable (fun x ↦ (η x)^2) τ := h.2.2.1.integrable (hη.continuous.pow 2)
    have hL : Integrable (fun x ↦ (φ x)^2) τ := by
      simpa only [φ,W,obstacleWeight,posPow,Pi.mul_apply,mul_pow,one_mul,← pow_mul] using
        obstacle_posPow_integrable_mul p u b M huM 8 1 hηI
    have hR : Integrable (fun x ↦ W x*(η x)^2) τ := by
      simpa only [W,obstacleWeight,posPow,one_mul] using obstacle_posPow_integrable_mul p u b M huM 4 1 hηI
    change _ ≤ M^4*(∫ x,W x*(η x)^2 ∂τ)
    rw [← integral_const_mul]
    apply integral_mono_ae hL (hR.const_mul _)
    filter_upwards [hWbound] with x hx
    have hW0 : 0 ≤ W x := obstacleWeight_nonneg _ _ _
    have h := mul_le_mul_of_nonneg_right ((le_abs_self (W x)).trans hx) hW0
    change (W x*η x)^2 ≤ M^4*(W x*(η x)^2)
    rw [mul_pow,pow_two (W x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  change (∫ x,(φ x)^2*‖roundH2Gradient q x‖^2 ∂μ) ≤ _
  refine hSecond.trans ((add_le_add (mul_le_mul_of_nonneg_left hWterm (by positivity))
    (mul_le_mul_of_nonneg_left hGrad (by norm_num))).trans ?_)
  have hj := mul_le_mul_of_nonneg_left hFirst (show 0 ≤ 8*M^2 by positivity)
  calc
    _ = (2*M^6/s)*E+8*M^2*J+8*M^10*G := by ring
    _ ≤ (2*M^6/s)*E+8*M^2*((16*M^4/(ε*s))*E+4*M^8*G)+8*M^10*G :=
      add_le_add_left (add_le_add_right hj _) _
    _ = _ := by ring

end YauGap.Geometry
