module

public import Gap.Moving.ActualSpatialFormula
public import Gap.Moving.ActualAveragingBudget
public import Gap.Moving.SpatialAverageNorm

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 800000 in
/-- The spatial portion of (W:2) for the actual saturated, time-averaged
positive scale, with explicit dimension-independent constants. -/
theorem actual_spatial_moving_scale_with_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
    (t*‖gradS v x‖^2 ≤ 4608*(v x)^2 ∧ t*|lapS v x| ≤ 4752*v x ∧
      Differentiable ℝ v ∧ DifferentiableAt ℝ (gradS v) x) ∧
    let G := fun l y => activeSaturation s (actualMovingDensity hn p h hε b u q) l y/l^97
    (96*t^96)*t*(∫ l in t..ε^2/32, |lapS (G l) x|) ≤ 4752*v x := by
  dsimp only
  let U := ε^2/32
  let H := actualMovingDensity hn p h hε b u q
  let m := activeSaturation s H
  let a := activeSaturationRemainder s H
  let G := fun l y => m l y / l^97
  let D := actualScaleInput hn p h hε b u q
  let v := movingScale s U heatCutoff D t
  let α := 96*t^96
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  have hα : 0 < α := by dsimp [α]; positivity
  have hU := ht.trans_le htU
  have hβ : 0 ≤ β := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    exact div_nonneg (scaleCeiling_pos hs (ht.trans_le (htU.trans hl.le))).le
      (pow_nonneg (hU.trans hl).le _)
  have hJ := actual_cutoff_spatial_jets hn p h (b := b) hs hε hM u q hq hu ht
  change (∀ l ∈ Icc t U, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ Icc t U) at hJ
  have hMap (y : Amb n) : MapsTo (fun l => (y,l)) (Icc t U) (univ ×ˢ Icc t U) :=
    fun l hl => ⟨mem_univ _,hl⟩
  have hk (y : Amb n) : Continuous (fun l : ℝ => (y,l)) := continuous_const.prodMk continuous_id
  have hComp (y : Amb n) : ContinuousOn (fun l => G l y) (Icc t U) := by
    change ContinuousOn ((fun z : Amb n × ℝ => G z.2 z.1) ∘ (fun l : ℝ => (y,l))) (Icc t U)
    exact hJ.2.1.comp (hk y).continuousOn (hMap y)
  have hV : v = fun y => α*((∫ l in t..U, G l y)+β) :=
    actual_spatial_scale_formula hn p h (b := b) hs hε hM u q hq hu ht htU
  have hT := round_time_integral_affine (g := G) htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2 α β x
  change gradS (fun y => α*((∫ l in t..U, G l y)+β)) x = _ ∧
    lapS (fun y => α*((∫ l in t..U, G l y)+β)) x = _ ∧
    Differentiable ℝ (fun y => α*((∫ l in t..U, G l y)+β)) ∧
    DifferentiableAt ℝ (gradS (fun y => α*((∫ l in t..U, G l y)+β))) x at hT
  rw [← hV] at hT
  have hS (l : ℝ) (hl : l ∈ Icc t U) :=
    actual_spatial_saturation hn p h hs hε hb hM u q hq hq₀ hu (ht.trans_le hl.1) hl.2 hx
  have hGP (l : ℝ) (hl : l ∈ Icc t U) : 0 < G l x :=
    div_pos (hS l hl).1 (pow_pos (ht.trans_le hl.1) _)
  have hSmooth (l : ℝ) (hl : l ∈ Icc t U) : ContDiff ℝ ∞ (m l) := by
    have hH := actual_moving_density_smooth hn p h (b := b) hs.le hε u q hq hu (ht.trans_le hl.1)
    exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hH).div_const _))
  let Y := fun l => ‖gradS (G l) x‖
  let Q := fun l => Y l ^ 2/G l x
  let Z := fun l => |lapS (G l) x|
  let B := fun l => (l*deriv (fun r => m r x) l+48*m l x)/l^97
  let C := fun l => (l*deriv (fun r => a r x) l+48*a l x)/l^97
  have hGc : ContinuousOn (fun l => gradS (G l) x) (Icc t U) := by
    let T := (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hF : ContinuousOn (fun l => fderiv ℝ (G l) x) (Icc t U) := by
      change ContinuousOn ((fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) ∘
        (fun l : ℝ => (x,l))) (Icc t U)
      exact hJ.2.2.1.comp (hk x).continuousOn (hMap x)
    exact T.continuous.comp_continuousOn hF
  have hY : ContinuousOn Y (Icc t U) := hGc.norm
  have hYI : IntervalIntegrable Y volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hQ : ContinuousOn Q (Icc t U) := (hY.pow 2).div (hComp x) (fun l hl => (hGP l hl).ne')
  have hQI : IntervalIntegrable Q volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hZ : ContinuousOn Z (Icc t U) := by
    have hF : ContinuousOn (fun l => fderiv ℝ (gradS (G l)) x) (Icc t U) := by
      change ContinuousOn ((fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) ∘
        (fun l : ℝ => (x,l))) (Icc t U)
      exact hJ.2.2.2.comp (hk x).continuousOn (hMap x)
    exact ((roundLapPost x).continuous.comp_continuousOn hF).abs
  have hZI : IntervalIntegrable Z volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hBud := actual_spatial_averaging_budget hn p h hs hε hb hM u q hq hq₀ hu ht htU hx
  have hB := hBud (fun l => m l x) (by left; rfl)
  have hC := hBud (fun l => a l x) (by right; exact mem_singleton_self _)
  change IntervalIntegrable B volume t U ∧ (∀ l ∈ Icc t U, 0 ≤ B l) ∧ α*(∫ l in t..U, B l) ≤ 144*v x at hB
  change IntervalIntegrable C volume t U ∧ (∀ l ∈ Icc t U, 0 ≤ C l) ∧ α*(∫ l in t..U, C l) ≤ 144*v x at hC
  have hQB (l : ℝ) (hl : l ∈ Icc t U) : t*Q l ≤ 32*B l := by
    have hp := (hS l hl).1
    have hl₀ := ht.trans_le hl.1
    have he : G l = (l^97)⁻¹ • m l := by funext y; simp only [Pi.smul_apply,smul_eq_mul,G,div_eq_mul_inv,mul_comm]
    have hEq : Q l = (‖gradS (m l) x‖^2/m l x)/l^97 := by
      unfold Q Y
      rw [he,congrFun (gradS_smul _ (hSmooth l hl)) x,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _))]
      change ((l^97)⁻¹ * ‖gradS (m l) x‖)^2 / ((l^97)⁻¹ * m l x) = _
      field_simp [hp.ne',hl₀.ne']
    have hh := div_le_div_of_nonneg_right (hS l hl).2.2.2.1 (pow_nonneg hl₀.le 97)
    have ht' := mul_le_mul_of_nonneg_right hl.1 (show 0 ≤ Q l by exact div_nonneg (sq_nonneg _) (hGP l hl).le)
    rw [hEq] at ht' ⊢
    have hEe : l*(‖gradS (m l) x‖^2/m l x)/l^97 = l*((‖gradS (m l) x‖^2/m l x)/l^97) := by ring
    rw [hEe] at hh
    exact ht'.trans (by simpa only [B,mul_div_assoc] using hh)
  have hZB (l : ℝ) (hl : l ∈ Icc t U) : t*Z l ≤ B l+32*C l := by
    have hl₀ := ht.trans_le hl.1
    have he : G l = (l^97)⁻¹ • m l := by funext y; simp only [Pi.smul_apply,smul_eq_mul,G,div_eq_mul_inv,mul_comm]
    have hEq : Z l = |lapS (m l) x|/l^97 := by
      unfold Z
      rw [he,congrFun (lapS_smul _ (hSmooth l hl)) x,Pi.smul_apply,smul_eq_mul,abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _)),div_eq_mul_inv,mul_comm]
    have hh := div_le_div_of_nonneg_right (hS l hl).2.2.2.2 (pow_nonneg hl₀.le 97)
    have ht' := mul_le_mul_of_nonneg_right hl.1 (abs_nonneg (lapS (G l) x))
    change t*Z l ≤ l*Z l at ht'
    rw [hEq] at ht' ⊢
    have heq : l*|lapS (m l) x|/l^97 = l*(|lapS (m l) x|/l^97) := by ring
    rw [heq,add_div,mul_div_assoc] at hh
    exact ht'.trans hh
  have hQa := intervalIntegral.integral_mono_on htU (hQI.const_mul t) (hB.1.const_mul 32) hQB
  simp only [intervalIntegral.integral_const_mul] at hQa
  have hZa := intervalIntegral.integral_mono_on htU (hZI.const_mul t) (hB.1.add (hC.1.const_mul 32)) hZB
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hB.1 (hC.1.const_mul 32),
    intervalIntegral.integral_const_mul] at hZa
  have hQb := mul_le_mul_of_nonneg_left hQa hα.le
  have hZb := mul_le_mul_of_nonneg_left hZa hα.le
  have hv : α*(∫ l in t..U, G l x) ≤ v x := by rw [hV]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hβ) hα.le
  have hv₀ : 0 ≤ v x := by
    have hi := intervalIntegral.integral_nonneg (μ := volume) htU (fun l hl => (hGP l hl).le)
    exact (mul_nonneg hα.le hi).trans hv
  have hQt : α*t*(∫ l in t..U, Q l) ≤ 4608*v x := by nlinarith only [hQb,hB.2.2]
  have hZt : α*t*(∫ l in t..U, Z l) ≤ 4752*v x := by nlinarith only [hZb,hB.2.2,hC.2.2]
  refine ⟨⟨?_,?_,hT.2.2.1,hT.2.2.2⟩,hZt⟩
  · change t*‖gradS v x‖^2 ≤ 4608*(v x)^2
    rw [hT.1]
    exact spatial_average_norm_sq ht.le htU hα.le hv₀ hY (hComp x) hGP hv hQt
  · change t*|lapS v x| ≤ 4752*v x
    rw [hT.2.1]
    exact spatial_average_abs ht.le htU hα.le hZt


/-- The spatial portion of (W:2) on the original saturated moving scale. -/
theorem actual_spatial_moving_scale (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
    t*‖gradS v x‖^2 ≤ 4608*(v x)^2 ∧ t*|lapS v x| ≤ 4752*v x ∧
      Differentiable ℝ v ∧ DifferentiableAt ℝ (gradS v) x :=
  (actual_spatial_moving_scale_with_budget hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1

end YauGap.Moving
