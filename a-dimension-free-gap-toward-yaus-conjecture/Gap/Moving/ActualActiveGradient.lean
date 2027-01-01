module

public import Gap.Moving.ActualCentralLinear

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace YauGap.Moving

/-- The active ceiling margin makes the cutoff agree with its linear branch
on an actual neighborhood of the point, including its spatial gradient. -/
theorem actual_active_saturation_gradient {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    v l x ≤ scaleCeiling s l/(2^52 : ℝ) →
      gradS (activeSaturation s H l) x = l • gradS (H l) x := by
  let H := actualMovingDensity hn p pair hε b u q
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let m := activeSaturation s H l
  let w := movingRawWeight H l
  let c := scaleCeiling s l
  change v l x ≤ c/(2^52 : ℝ) → gradS m x = l • gradS (H l) x
  intro hSmall
  have hS : ContDiff ℝ ∞ (H l) := actual_moving_density_smooth hn p pair (s := s) (b := b) hs.le hε u q hq hu hl
  have hX := actual_raw_scale_small_ceiling hn p pair hs hε hb hM u q hq hq₀ hu hl hlU hx hSmall
  have hMargin : w x/c < 1/2 := hX.1
  have hp := actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx
  have hc : 0 < c := scaleCeiling_pos hs hl
  have hPos : 0 < w x/c := div_pos (mul_pos hl hp) hc
  have hCont : ContinuousAt (fun x => w x/c) x := (hS.continuous.const_mul l).continuousAt.div_const c
  have he : m =ᶠ[𝓝 x] w := by
    filter_upwards [hCont.eventually (lt_mem_nhds hPos),hCont.eventually (gt_mem_nhds hMargin)]
      with y hy hz
    change c*heatCutoff (w y/c) = w y
    rw [heatCutoff_eq_id hy.le hz.le,mul_div_cancel₀ _ hc.ne']
  have hEq : fderiv ℝ m x = fderiv ℝ w x := he.fderiv_eq
  have hw : gradS w x = l • gradS (H l) x := congrFun (gradS_smul l hS) x
  rw [← hw]
  unfold gradS gradient
  rw [hEq]

end YauGap.Moving
