module

public import Gap.Angular.ActualSingleBandCurl
public import Gap.Angular.BorelLocalizedCurl
public import Gap.Moving.ActualScaleJointDerivative

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual positive-time Bellman scale, viewed as a jointly Borel
function on its open physical strip and extended by zero off the strip. -/
theorem actual_single_scale_strip_borel
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    Measurable (fun z : ℝ × Amb n ↦ if z.1 ∈ Ioo 0 (ε^2/32) then v z.1 z.2 else 0) := by
  classical
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let U := {z : ℝ × Amb n | z.1 ∈ Ioo 0 (ε^2/32)}
  have hU : MeasurableSet U := measurableSet_Ioo.preimage measurable_fst
  have hV : ContinuousOn (Function.uncurry v) U := by
    intro z hz
    have hz' : z.1 ∈ Ioo 0 (ε^2/32) := hz
    have hDer := actual_moving_scale_strict_joint_derivative hn p h (b := b) hs hε hM u q hq hu hz'.1 hz'.2 z.2
    have hc := hDer.continuousAt
    have hSwap : ContinuousAt (Prod.swap : ℝ × Amb n → Amb n × ℝ) z := continuous_swap.continuousAt
    exact (hc.comp (f := Prod.swap) (x := z) hSwap).continuousWithinAt
  exact hV.measurable_piecewise continuous_const.continuousOn hU

/-- The real single-obstacle dyadic weak curl has a measurable
negative-Sobolev trajectory with the exact (W13) local quantities and
genuine distributional support. -/
theorem actual_moving_partition_curl_trajectory {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s : ℝ} (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
      let W := obstacleWeight b (weightedH2Value p u)
      let dW := obstacleWeightedGrad b p u
      let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
      let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      ∀ {T : ℝ}, 0 < T → T ≤ 1 → 2*T ≤ ε^2/32 →
      ∀ j : ℤ, let U := {r : ℝ | Real.exp r ≤ T ∧
        (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
      let S r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
      let J r := (∫ x in S r,hsSq (Z x) ∂round n)+
        s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S r,E x ∂weighted ρ)
      let B r := {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2}
      ∃ Y : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r), Measurable (fun r ↦ ‖Y r‖^2) ∧
        (∀ r ∈ U, ‖Y r‖^2 ≤ D*(1+(2:ℝ)^j)*J r ∧ RankThreeDistributionSupported (Y r) (B r)) ∧
        (∀ r ∈ U, ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n (Real.exp r) F,Y r⟫_ℝ =
          ∫ x,movingDualBandCutoff s (v (Real.exp r)) j x*normalTensorSobolevPair ρ W A dW F.val x ∂round n) ∧
        ∀ r ∉ U, Y r = 0 := by
  obtain ⟨D,hD,hData⟩ := actual_moving_partition_weak_curl_cost hε hε₁ hb hM
  refine ⟨D,hD,?_⟩
  intro n hn hn₂ ρ A p h s hs u q y hq hXq hq₀ hu
  dsimp only
  intro T hT hT₁ hTU j
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • (ρ x • complement A x)
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let U := {r : ℝ | Real.exp r ≤ T ∧
    (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1}
  let S r := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s v (Real.exp r)
  let J r := (∫ x in S r,hsSq (Z x) ∂round n)+
    s^2*Real.exp r*(∫ x in S r,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S r,E x ∂weighted ρ)
  let B r := {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2}
  let v₀ (r : ℝ) (x : Amb n) := if Real.exp r ∈ Ioo 0 (ε^2/32) then v (Real.exp r) x else 0
  let χ r x := movingDualBandCutoff s (v₀ r) j x
  let N r := Real.sqrt (D*(1+(2:ℝ)^j)*J r)
  have huB : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  have hχB (r : ℝ) (x : Amb n) : ‖χ r x‖ ≤ 1 := by
    change ‖movingDualBandBump j _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (movingDualBandBump_bounds j _).1]
    exact (movingDualBandBump_bounds j _).2
  have hv₀ : Measurable (Function.uncurry v₀) :=
    (actual_single_scale_strip_borel hn p h (b := b) hs hε hM u q hq hu).comp
      ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hχm : Measurable (Function.uncurry χ) := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv₀).sub_const _).div_const _)
  have hU : MeasurableSet U := (measurableSet_le Real.measurable_exp measurable_const).inter
    (measurableSet_le ((Real.measurable_exp.pow_const (48:ℕ)).const_mul _) measurable_const)
  have hχE (r : ℝ) (hr : r ∈ U) (x : Amb n) : χ r x = movingDualBandCutoff s (v (Real.exp r)) j x := by
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    have hcond : Real.exp r ∈ Ioo 0 (ε^2/32) := ⟨ht,by linarith only [ht,hrt,hTU]⟩
    have he : v₀ r = v (Real.exp r) := funext fun _ ↦ if_pos hcond
    change movingDualBandCutoff s (v₀ r) j x = _
    rw [he]
  have hSupport (r : ℝ) (hr : r ∈ U) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hxB : x ∉ B r) :
      χ r x = 0 := by
    rw [hχE r hr]
    apply movingDualBandBump_zero
    intro hx'
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hEq : |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ Real.log 2 := by
      rw [abs_le]
      have h₁ := (lt_div_iff₀ hlog).mp hx'.1
      have h₂ := (div_lt_iff₀ hlog).mp hx'.2
      constructor <;> nlinarith only [h₁,h₂]
    exact hxB ⟨hx,hEq⟩
  have hBound (r : ℝ) (hr : r ∈ U) (F : SmoothRankThreeFields n) :
      |∫ x,χ r x*normalTensorSobolevPair ρ W A dW F.val x ∂round n| ≤ N r*‖rankThreeSobolevJet n (Real.exp r) F‖ := by
    simp_rw [hχE r hr]
    have ht := Real.exp_pos r
    have hrt : Real.exp r ≤ T := hr.1
    exact hData hn hn₂ p h hs u q y hq hXq hq₀ hu ht (hrt.trans hT₁) (by linarith only [hrt,hTU]) j hr.2 F
  have hJ (r : ℝ) : 0 ≤ J r := by
    have hE : 0 ≤ ∫ x in S r,E x ∂weighted ρ := by
      apply integral_nonneg_of_ae
      refine ae_restrict_of_ae ?_
      filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
      exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))
    exact add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg hs.le hE)
  obtain ⟨Y,hYm,hYN,hPair,hOutside⟩ := weighted_normalCurl_trajectory hn h hW hχm hχB Real.measurable_exp
    Real.exp_pos hU hSupport N (fun _ _ ↦ Real.sqrt_nonneg _) hBound
  refine ⟨Y,hYm,(fun r hr ↦ ⟨?_,(hYN r hr).2⟩),?_,hOutside⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hYN r hr).1 2
    dsimp only [N] at hsq
    have hK : 0 ≤ D*(1+(2:ℝ)^j)*J r := by positivity [hJ r]
    rwa [Real.sq_sqrt hK] at hsq
  · intro r hr F
    have hp := hPair r hr F
    simpa only [hχE r hr] using hp

end YauGap.Geometry
