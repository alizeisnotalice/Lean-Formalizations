module

public import Gap.Moving.ActualTemporalScale
public import Gap.Moving.ActualMovingGradient
public import Gap.Moving.ActualMovingLap
public import Gap.Moving.SpatialSaturation

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The raw heat weight before the upper cutoff. -/
def movingRawWeight (H : ℝ → Amb n → ℝ) (l : ℝ) (x : Amb n) : ℝ := l*H l x

/-- Spatially varying portion at times before saturation is replaced by the ceiling. -/
def activeSaturation (s : ℝ) (H : ℝ → Amb n → ℝ) (l : ℝ) (x : Amb n) : ℝ :=
  scaleCeiling s l * heatCutoff (movingRawWeight H l x / scaleCeiling s l)

def activeSaturationRemainder (s : ℝ) (H : ℝ → Amb n → ℝ) (l : ℝ) (x : Amb n) : ℝ :=
  scaleCeiling s l * cutoffRemainder (movingRawWeight H l x / scaleCeiling s l)

theorem hasDerivAt_scaleCeiling (s : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (scaleCeiling s) (-48 * scaleCeiling s l / l) l := by
  have h := (hasDerivAt_const l s).div (hasDerivAt_pow 48 l) (pow_ne_zero _ hl.ne')
  unfold scaleCeiling
  convert h using 1
  norm_num
  rw [show l^48 = l^47*l by ring]
  field_simp [hl.ne']
  <;> ring

theorem lapS_smul (c : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    lapS (c • f) = c • lapS f := by
  funext x
  change LinearMap.trace ℝ (Amb n) (hessS (c • f) x).toLinearMap =
    c*LinearMap.trace ℝ (Amb n) (hessS f x).toLinearMap
  rw [congrFun (hessS_smul c hf) x,Pi.smul_apply,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]

theorem actual_moving_density_smooth (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) : ContDiff ℝ ∞ (actualMovingDensity hn p h hε b u q l) := by
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) f l
  let W := obstacleWeight b (weightedH2Value p u)
  let R := auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p G
  have hfM : ∀ᵐ y ∂weighted ρ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hy hqy
    exact hy.trans_le hqy
  have huM : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  have hGM := intrinsicAuxiliaryGraph_le_const hn p h (pow_pos hε 2) l M hfM
  have hW := obstacleWeight_integrable p h u b M huM
  have hR : Integrable R (weighted ρ) := (obstacleWeight_integrable p h G 0 M hGM).const_mul _
  exact stressHeatApply_smooth hn h hl (hW.add hR)

/-- Spatial estimates before integrating the actual positive scale.
The cutoff Laplacian contributes the derivative of its concavity remainder. -/
theorem actual_spatial_saturation (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p h hε b u q
    let m := activeSaturation s H
    let a := activeSaturationRemainder s H
    let d := l * deriv (fun r => m r x) l + 48*m l x
    let e := l * deriv (fun r => a r x) l + 48*a l x
    0 < m l x ∧ 0 ≤ a l x ∧ a l x ≤ m l x ∧
      l*(‖gradS (m l) x‖^2 / m l x) ≤ 32*d ∧
      l*|lapS (m l) x| ≤ d+32*e := by
  dsimp only
  let H := actualMovingDensity hn p h hε b u q
  let w := movingRawWeight H
  let c := scaleCeiling s
  let d := deriv (fun r => w r x) l
  let E := l*d+48*w l x
  let Hdot := deriv (fun r => H r x) l
  have hH := actualMovingDensity_positive hn p h (b := b) hs.le hε hM u q hq hq₀ hu hl hx
  have hw₀ : 0 < w l x := mul_pos hl hH
  have hc : 0 < c l := div_pos hs (pow_pos hl _)
  have hHs : ContDiff ℝ ∞ (H l) := actual_moving_density_smooth hn p h (b := b) hs.le hε u q hq hu hl
  have hws : ContDiff ℝ ∞ (w l) := hHs.const_smul l
  have hHd := (actual_moving_normal_score hn p h hs.le hε hb hM u q hq hu hl hlU hx).1
  have hwd := (hasDerivAt_id l).mul hHd.1.hasDerivAt
  change HasDerivAt (fun r => w r x) (1*H l x+l*Hdot) l at hwd
  have hE₀ : 0 ≤ Hdot+(5/8)*H l x/l := by
    have hi := hHd.2
    change -(5/8)*H l x/l ≤ Hdot at hi
    exact neg_le_iff_add_nonneg.mp (by simpa only [neg_div,neg_mul] using hi)
  have hEeq : E = l^2*(Hdot+(5/8)*H l x/l) + (387/8)*w l x := by
    dsimp [E,d]
    rw [hwd.deriv]
    dsimp only [w,movingRawWeight]
    field_simp [hl.ne']
    <;> ring
  have hE : 0 ≤ E := by rw [hEeq]; positivity
  have hG := actual_moving_density_grad_sq_le hn p h hs.le hε hb hM u q hq hu hl hlU hx
  change ‖gradS (H l) x‖^2 ≤ 32*H l x*(Hdot+(5/8)*H l x/l) at hG
  have hgrad : l*(‖gradS (w l) x‖^2 / w l x) ≤ 32*E := by
    have hS : w l = l • H l := rfl
    rw [hS,congrFun (gradS_smul l hHs) x,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    change l * ((l*‖gradS (H l) x‖)^2/(l*H l x)) ≤ 32*E
    have hEq : l * ((l*‖gradS (H l) x‖)^2/(l*H l x)) =
        l^2*(‖gradS (H l) x‖^2/(H l x)) := by field_simp [hl.ne',hH.ne']
    rw [hEq,hEeq]
    have hi : ‖gradS (H l) x‖^2/(H l x) ≤ 32*(Hdot+(5/8)*H l x/l) := by
      rw [div_le_iff₀ hH]
      nlinarith only [hG]
    have hi' := mul_le_mul_of_nonneg_left hi (sq_nonneg l)
    have hw₀' := hw₀.le
    linarith only [hi',hw₀']
  have hL := actual_moving_density_lap_le hn p h hs.le hε hb hM u q hq hu hl hlU hx
  change |lapS (H l) x| ≤ Hdot+(5/4)*H l x/l at hL
  have hlap : l*|lapS (w l) x| ≤ E := by
    have hS : w l = l • H l := rfl
    rw [hS,congrFun (lapS_smul l hHs) x,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hl,hEeq]
    have hL' := mul_le_mul_of_nonneg_left hL (sq_nonneg l)
    have he : l^2*(Hdot+(5/4)*H l x/l) =
        l^2*(Hdot+(5/8)*H l x/l) + (5/8)*w l x := by
      dsimp only [w,movingRawWeight]
      field_simp [hl.ne']
      <;> ring
    rw [he] at hL'
    linarith only [hL',hw₀.le]
  have hsp := spatial_saturation_bounds hn hws hl hc hx hw₀ hE hgrad hlap
  have htime := scaled_cutoff_time_derivative (c := c) hl hc (hasDerivAt_scaleCeiling s hl)
    (show HasDerivAt (fun r => w r x) d l from by rw [show d = _ from hwd.deriv]; exact hwd)
  change _ = saturationSlope (w l x/c l)*E ∧
    _ = (-deriv saturationSlope (w l x/c l))*(w l x/c l)*E at htime
  have hr := div_pos hw₀ hc
  have hcut : 0 < heatCutoff (w l x/c l) := by
    by_cases hlow : w l x/c l ≤ 1/2
    · rwa [heatCutoff_eq_id hr.le hlow]
    · have hp := heatCutoff_monotone (le_of_not_ge hlow)
      rw [heatCutoff_eq_id (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl] at hp
      exact (by norm_num : (0 : ℝ) < 1/2).trans_le hp
  refine ⟨mul_pos hc hcut,mul_nonneg hc.le (cutoffRemainder_nonneg hr.le),
    mul_le_mul_of_nonneg_left (cutoffRemainder_le hr.le) hc.le,?_,?_⟩
  · rw [show l * deriv (fun r => activeSaturation s H r x) l + 48 * activeSaturation s H l x = _
      from htime.1]
    calc _ ≤ 32*saturationSlope (w l x/c l)*E := hsp.1
         _ = _ := by ring
  · rw [show l * deriv (fun r => activeSaturation s H r x) l + 48 * activeSaturation s H l x = _
      from htime.1,
     show l * deriv (fun r => activeSaturationRemainder s H r x) l + 48 *
        activeSaturationRemainder s H l x = _ from htime.2]
    calc _ ≤ saturationSlope (w l x/c l)*E +
        32*(-deriv saturationSlope (w l x/c l))*(w l x/c l)*E := hsp.2
         _ = _ := by ring

end YauGap.Moving
