module

public import Gap.Moving.JointTimeIntegralDerivative
public import Gap.Moving.ActualSpatialFormula

@[expose] public noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace YauGap.Moving

/-- Strict joint differentiability of the true scalar moving scale at
every positive time before the original ceiling. -/
theorem actual_moving_scale_strict_joint_derivative {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t < ε^2/32) (x : Amb n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    HasStrictFDerivAt (fun r : Amb n × ℝ => v r.2 r.1)
      (fderiv ℝ (fun r : Amb n × ℝ => v r.2 r.1) (x,t)) (x,t) := by
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let H := actualMovingDensity hn p pair hε b u q
  let G := fun l y => activeSaturation s H l y/l^97
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  let Φ := fun r : Amb n × ℝ => ∫ l in r.2..U, G l r.1
  let J := fun r : Amb n × ℝ => (96*r.2^96)*(Φ r+β)
  have hJ := actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu (half_pos ht)
  have h₁ (l : ℝ) (hl : l ∈ Icc (t/2) U) : Differentiable ℝ (G l) :=
    (hJ.1 l hl).differentiable (by simp)
  have hΦ := joint_time_integral_hasStrictFDerivAt (X := Amb n) (f := G) (half_lt_self ht)
    htU h₁ hJ.2.1 hJ.2.2.1 x
  have hN := (((hasStrictDerivAt_pow 96 t).const_mul 96).hasStrictFDerivAt.comp (x,t)
    (snd ℝ (Amb n) ℝ).hasStrictFDerivAt).mul (hΦ.add_const β)
  have hEq : J =ᶠ[𝓝 (x,t)] fun r : Amb n × ℝ => v r.2 r.1 := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds ht),
      continuous_snd.continuousAt.eventually (gt_mem_nhds htU)] with r hr₁ hr₂
    have h := actual_spatial_scale_formula hn p pair (b := b) hs hε hM u q hq hu hr₁ hr₂.le
    exact (congrFun h r.1).symm
  have hOut := hN.congr_of_eventuallyEq hEq
  change HasStrictFDerivAt (fun r : Amb n × ℝ => v r.2 r.1)
    (fderiv ℝ (fun r : Amb n × ℝ => v r.2 r.1) (x,t)) (x,t)
  rwa [hOut.hasFDerivAt.fderiv]

end YauGap.Moving
