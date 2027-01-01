module

public import Gap.Moving.ActualTemporalScale

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- The ordinary time derivative of the averaged scale on the physical sphere. -/
theorem actual_moving_scale_hasDerivAt {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t < ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let D := actualScaleInput hn p h hε b u q
    let m := fun l => saturatedScale s U heatCutoff D l x
    HasDerivAt (scaleAverage m) (96*(scaleAverage m t-m t)/t) t := by
  let U := ε^2/32
  let H := actualMovingDensity hn p h hε b u q
  let D := actualScaleInput hn p h hε b u q
  let m := fun l => saturatedScale s U heatCutoff D l x
  have hH (l : ℝ) (hl : l ∈ Ioc 0 U) : DifferentiableAt ℝ (fun r => H r x) l :=
    (actual_moving_normal_score hn p h hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1
  have hDEq (l : ℝ) (hl : l ∈ Ioc 0 U) : D l x = H l x :=
    actualScaleInput_eq hn p h hε b u q hl
  have hDm : Measurable (fun l => D l x) := by
    have hc : ContinuousOn (fun l => H l x) (Ioc 0 U) :=
      fun l hl => (hH l hl).continuousAt.continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hDP (l : ℝ) (hl : 0 < l) : 0 ≤ D l x := by
    by_cases hi : l ∈ Ioc 0 U
    · rw [hDEq l hi]
      apply stressHeatApply_nonneg hn hl hx h.2.2.1.2.1
      exact ae_of_all _ fun y => add_nonneg (obstacleWeight_nonneg _ _ _)
        (mul_nonneg (by unfold auxiliaryCorrectionCoeff; positivity : 0 ≤ auxiliaryCorrectionCoeff ε*l^4)
          (obstacleWeight_nonneg _ _ _))
    · change 0 ≤ if l ∈ Ioc 0 U then H l x else 0
      rw [ite_eq_right hi]
  have hDc : ContinuousAt (fun l => D l x) t := by
    apply ((hH t ⟨ht,htU.le⟩).continuousAt).congr
    filter_upwards [lt_mem_nhds ht,gt_mem_nhds htU] with l h₁ h₂
    exact (hDEq l ⟨h₁,h₂.le⟩).symm
  have hCeil : ContinuousAt (scaleCeiling s) t := continuousAt_const.div (continuousAt_id.pow _)
    (pow_ne_zero _ ht.ne')
  have hMc : ContinuousAt m t := by
    let z := fun l => l*D l x/scaleCeiling s l
    have hz : ContinuousAt z t := (continuousAt_id.mul hDc).div hCeil (scaleCeiling_pos hs ht).ne'
    have hcut : ContinuousAt (heatCutoff ∘ z) t :=
      (hasDerivAt_heatCutoff (z t)).continuousAt.comp (f := z) hz
    have he : ContinuousAt (fun l => scaleCeiling s l * heatCutoff (z l)) t := hCeil.mul hcut
    apply he.congr
    filter_upwards [gt_mem_nhds htU] with l hl
    change _ = saturatedScale s U heatCutoff D l x
    rw [saturatedScale,ite_eq_left hl.le]
  exact hasDerivAt_scaleAverage ht (half_lt_self ht)
    (saturatedScale_integrable hs hDP hDm (half_pos ht)) hMc

end YauGap.Moving
