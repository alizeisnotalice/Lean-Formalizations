module

public import Gap.Moving.ActualSpatialScale
public import Gap.Moving.ActualCentralLinear
public import Mathlib.Topology.Order.ProjIcc

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Exact Bochner representation for the spatial gradient of the
actual moving scale. The tail beyond the ceiling contributes zero. -/
theorem actual_moving_gradient_formula (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) (x : Amb n) :
    let U := ε^2/32
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let G := fun l y => activeSaturation s H l y/l^97
    gradS (v t) x = (96*t^96) • (∫ l in t..U, gradS (G l) x) := by
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let G := fun l y => activeSaturation s H l y/l^97
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  have hJ := actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu ht
  have hV : v t = fun y => (96*t^96)*((∫ l in t..U, G l y)+β) :=
    actual_spatial_scale_formula hn p pair (b := b) hs hε hM u q hq hu ht htU
  change gradS (v t) x = _
  rw [hV]
  exact (round_time_integral_affine (g := G) htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
    (96*t^96) β x).1

set_option maxHeartbeats 800000 in
/-- Differentiating the actual moving gradient in heat time leaves only
the lower endpoint of its compact spatial integral. -/
theorem actual_moving_gradient_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t < ε^2/32) (x : Amb n) :
    let U := ε^2/32
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let m := activeSaturation s H
    HasDerivAt (fun l => gradS (v l) x) ((96/t) • (gradS (v t) x-gradS (m t) x)) t := by
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let m := activeSaturation s H
  let G := fun l y => m l y/l^97
  let f := fun l => gradS (G l) x
  have ht₂ : t/2 ≤ U := (div_le_self ht.le (by norm_num)).trans htU.le
  have hJ := actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu (half_pos ht)
  have hJf : ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1)
      (univ ×ˢ Icc (t/2) U) := hJ.2.2.1
  let L := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  let j : ℝ → Amb n × ℝ := fun l => (x,l)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hj' : MapsTo j (Icc (t/2) U) (univ ×ˢ Icc (t/2) U) := fun l hl => ⟨mem_univ x,hl⟩
  have hFc : ContinuousOn f (Icc (t/2) U) := by
    have hc : ContinuousOn ((fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) ∘ j) (Icc (t/2) U) :=
      hJf.comp hj.continuousOn hj'
    change ContinuousOn (fun l => fderiv ℝ (G l) x) (Icc (t/2) U) at hc
    change ContinuousOn (fun l => proj x (L (fderiv ℝ (G l) x))) (Icc (t/2) U)
    exact (proj x).continuous.comp_continuousOn (L.continuous.comp_continuousOn hc)
  let fExt := IccExtend ht₂ (fun l : Icc (t/2) U => f l)
  have hExt : Continuous fExt := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hFc)
  have hEx (l : ℝ) (hl : l ∈ Icc (t/2) U) : fExt l = f l := IccExtend_of_mem _ _ hl
  have hIt (r : ℝ) (hr : r ∈ Icc (t/2) U) :
      (∫ l in r..U, fExt l) = ∫ l in r..U, f l := by
    apply intervalIntegral.integral_congr
    intro l hl
    rw [uIcc_of_le hr.2] at hl
    exact hEx l ⟨hr.1.trans hl.1,hl.2⟩
  let F := fun r : ℝ => (96*r^96) • (∫ l in r..U, fExt l)
  have h₀ := ((hasDerivAt_pow 96 t).const_mul 96).smul
    (intervalIntegral.integral_hasStrictDerivAt_left (hExt.intervalIntegrable t U)
      (hExt.stronglyMeasurableAtFilter _ _) hExt.continuousAt).hasDerivAt
  change HasDerivAt F _ t at h₀
  have hF : F =ᶠ[𝓝 t] fun r => gradS (v r) x := by
    filter_upwards [lt_mem_nhds (half_lt_self ht),gt_mem_nhds htU] with r hrl hru
    have hr := (half_pos ht).trans hrl
    have he := actual_moving_gradient_formula hn p pair (b := b) hs hε hM u q hq hu hr hru.le x
    change gradS (v r) x = (96*r^96) • (∫ l in r..U, f l) at he
    dsimp only [F]
    rw [hIt r ⟨hrl.le,hru.le⟩,← he]
  have h₁ := h₀.congr_of_eventuallyEq hF.symm
  change HasDerivAt (fun l => gradS (v l) x) _ t
  convert h₁ using 1
  have htI : t ∈ Icc (t/2) U := ⟨(half_lt_self ht).le,htU.le⟩
  rw [hEx t htI,hIt t htI]
  have hMsm := (actual_moving_density_smooth hn p pair (s := s) (b := b) hs.le hε u q hq hu ht)
  have hm : ContDiff ℝ ∞ (m t) := by
    dsimp only [m,activeSaturation,movingRawWeight]
    exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hMsm).div_const _))
  have hEq : f t = (t^97)⁻¹ • gradS (m t) x := by
    dsimp only [f]
    rw [show G t = (t^97)⁻¹ • m t from funext fun y => by simp only [G,Pi.smul_apply,smul_eq_mul]; ring,
      congrFun (gradS_smul _ hm) x,Pi.smul_apply]
  have hv := actual_moving_gradient_formula hn p pair (b := b) hs hε hM u q hq hu ht htU.le x
  change gradS (v t) x = (96*t^96) • (∫ l in t..U, f l) at hv
  change (96/t) • (gradS (v t) x-gradS (m t) x) =
    (96*t^96) • -f t+(96*(96*t^95)) • (∫ l in t..U, f l)
  have hLhs : (96/t)*(96*t^96) = (96:ℝ)*(96*t^95) := by
    rw [show t^96=t^95*t by ring]
    field_simp [ht.ne']
  have hRhs : (96*t^96)*(t^97)⁻¹ = 96/t := by
    rw [show t^97=t^96*t by ring]
    field_simp [ht.ne']
  rw [hv,hEq]
  simp only [smul_sub,smul_neg,smul_smul,hLhs,hRhs]
  abel

end YauGap.Moving
