module

public import Gap.Moving.ActualGradientTime
public import Gap.Moving.ActualScoreAngleBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

/-- The positive-time averaged gradient, written directly against its
true Pareto density and the original saturated gradient. -/
theorem actual_gradient_time_integral {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) (x : Amb n) :
    let U := ε^2/32
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let m := activeSaturation s H
    let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
    IntervalIntegrable Z volume t U ∧ gradS (v t) x = ∫ l in t..U, Z l := by
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let m := activeSaturation s H
  let G := fun l y => m l y/l^97
  let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
  let J := Icc t U
  have hJ := actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu ht
  let K := fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1
  let j := fun l : ℝ => (x,l)
  have hK : ContinuousOn K (univ ×ˢ J) := hJ.2.2.1
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hKj : ContinuousOn (K ∘ j) J :=
    hK.comp hj.continuousOn (fun l hl => ⟨mem_univ x,hl⟩)
  let D := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hG : ContinuousOn (fun l => gradS (G l) x) J := by
    change ContinuousOn (D ∘ (K ∘ j)) J
    exact D.continuous.comp_continuousOn hKj
  have he (l : ℝ) (hl : l ∈ J) : Z l = (96*t^96) • gradS (G l) x := by
    have hsmooth := actual_moving_density_smooth hn p pair (s := s) (b := b) hs.le hε u q hq hu
      (ht.trans_le hl.1)
    have hm : ContDiff ℝ ∞ (m l) := by
      dsimp only [m,activeSaturation,movingRawWeight]
      exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hsmooth).div_const _))
    have hE : G l = (l^97)⁻¹ • m l := by
      funext y
      simp only [G,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    change movingHeatTimeDensity t l • gradS (m l) x = _
    rw [hE,congrFun (gradS_smul _ hm) x,Pi.smul_apply,smul_smul]
    rfl
  have hc : ContinuousOn Z J := (hG.const_smul (96*t^96)).congr (by intro l hl; exact he l hl)
  have hInt : IntervalIntegrable Z volume t U :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le htU])
  have h := actual_moving_gradient_formula hn p pair (b := b) hs hε hM u q hq hu ht htU x
  change gradS (v t) x = (96*t^96) • (∫ l in t..U, gradS (G l) x) at h
  change IntervalIntegrable Z volume t U ∧ gradS (v t) x = _
  refine ⟨hInt,h.trans ?_⟩
  rw [← intervalIntegral.integral_smul]
  symm
  apply intervalIntegral.integral_congr
  intro l hl
  apply he l
  change l ∈ Icc t (ε^2/32)
  rwa [← uIcc_of_le htU]

end YauGap.Moving
