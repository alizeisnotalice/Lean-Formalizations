module

public import Gap.Moving.ActualAveragingBudget
public import Gap.Moving.ActualCutoffJets
public import Gap.Moving.MovingScoreCS
public import Gap.Moving.HeatErrorMoments

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

/-- The upper cutoff never increases a nonnegative raw weight. -/
theorem heatCutoff_le_input {r : ℝ} (hr : 0 ≤ r) : heatCutoff r ≤ r := by
  have h := intervalIntegral.integral_mono_on hr
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) 0 r)
    (intervalIntegrable_const (c := (1:ℝ))) (fun l _ => by
      exact sub_le_self _ (Real.smoothTransition.nonneg _))
  simpa [heatCutoff] using h

/-- The scalarized saturated gradient bound with the genuine raw heat
  density replacing the capped density. -/
theorem actual_saturated_gradient_point {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p pair hε b u q
    let m := activeSaturation s H
    let E := l*deriv (fun r => m r x) l+48*m l x
    ‖gradS (m l) x‖^2 ≤ 32*E*H l x := by
  let H := actualMovingDensity hn p pair hε b u q
  let m := activeSaturation s H
  let E := l*deriv (fun r => m r x) l+48*m l x
  change ‖gradS (m l) x‖^2 ≤ 32*E*H l x
  have hSat := actual_spatial_saturation hn p pair hs hε hb hM u q hq hq₀ hu hl hlU hx
  have hM₀ : 0 < m l x := hSat.1
  have hLate := hSat.2.2.2.1
  change l*(‖gradS (m l) x‖^2/m l x) ≤ 32*E at hLate
  have hCeil := scaleCeiling_pos hs hl
  have hR : 0 ≤ H l x := (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
  have hSmall : m l x ≤ l*H l x := by
    change scaleCeiling s l*heatCutoff (l*H l x/scaleCeiling s l) ≤ l*H l x
    have hh := heatCutoff_le_input (div_nonneg (mul_nonneg hl.le hR) hCeil.le)
    exact (mul_le_mul_of_nonneg_left hh hCeil.le).trans_eq (by field_simp [hCeil.ne'])
  have h₀ := mul_le_mul_of_nonneg_right hLate hM₀.le
  rw [mul_assoc,div_mul_cancel₀ _ hM₀.ne'] at h₀
  have hE : 0 ≤ 32*E := (mul_nonneg hl.le (div_nonneg (sq_nonneg _) hM₀.le)).trans hLate
  have h := h₀.trans (mul_le_mul_of_nonneg_left hSmall hE)
  rw [show 32*E*(l*H l x)=l*(32*E*H l x) by ring] at h
  exact le_of_mul_le_mul_left h hl

end YauGap.Moving
