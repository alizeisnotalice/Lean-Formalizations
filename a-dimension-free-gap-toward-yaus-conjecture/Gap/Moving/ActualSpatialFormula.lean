module

public import Gap.Moving.ActualCutoffJets

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Split the moving time average into its true compact part and ceiling tail. -/
theorem scaleAverage_split {s t U : ℝ} (ht : 0 < t) (htU : t ≤ U) {m g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume t U)
    (hm : EqOn (fun l => m l/l^97) g (Ioc t U))
    (htail : EqOn m (scaleCeiling s) (Ioi U)) :
    scaleAverage m t = 96*t^96*((∫ l in t..U, g l)+(∫ l in Ioi U, scaleCeiling s l/l^97)) := by
  let f := fun l => m l/l^97
  have hU := ht.trans_le htU
  have he : EqOn f (fun l => scaleCeiling s l/l^97) (Ioi U) := by
    intro l hl
    exact congrArg (fun z : ℝ => z/l^97) (htail hl)
  have hFi : IntegrableOn f (Ioi t) := by
    rw [← Ioc_union_Ioi_eq_Ioi htU]
    exact (hg.1.congr_fun hm.symm measurableSet_Ioc).union
      ((scaleCeiling_integrable hU).congr_fun he.symm measurableSet_Ioi)
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi hFi htU
  have hi : (∫ l in t..U, f l) = ∫ l in t..U, g l := by
    rw [intervalIntegral.integral_of_le htU,intervalIntegral.integral_of_le htU]
    exact setIntegral_congr_fun measurableSet_Ioc hm
  have hi₂ : (∫ l in Ioi U, f l) = ∫ l in Ioi U, scaleCeiling s l/l^97 :=
    setIntegral_congr_fun measurableSet_Ioi he
  rw [hi,hi₂] at hSplit
  change 96*t^96 * (∫ l in Ioi t, f l) = _
  exact congrArg (fun z : ℝ => (96*t^96)*z) (by linarith only [hSplit])

set_option maxHeartbeats 500000 in
theorem actual_spatial_scale_formula (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) :
    let U := ε^2/32
    let G := fun l y => activeSaturation s (actualMovingDensity hn p h hε b u q) l y / l^97
    let β := ∫ l in Ioi U, scaleCeiling s l/l^97
    movingScale s U heatCutoff (actualScaleInput hn p h hε b u q) t =
      fun y => (96*t^96)*((∫ l in t..U, G l y)+β) := by
  dsimp only
  let U := ε^2/32
  let H := actualMovingDensity hn p h hε b u q
  let m := activeSaturation s H
  let G := fun l y => m l y / l^97
  let D := actualScaleInput hn p h hε b u q
  have hJ := actual_cutoff_spatial_jets hn p h (b := b) hs hε hM u q hq hu ht
  change (∀ l ∈ Icc t U, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ Icc t U) at hJ
  have hMap (y : Amb n) : MapsTo (fun l => (y,l)) (Icc t U) (univ ×ˢ Icc t U) :=
    fun l hl => ⟨mem_univ _,hl⟩
  have hComp (y : Amb n) : ContinuousOn (fun l => G l y) (Icc t U) := by
    let f := fun z : Amb n × ℝ => G z.2 z.1
    let k := fun l : ℝ => (y,l)
    have hmap : Continuous k := continuous_const.prodMk continuous_id
    have hc : ContinuousOn f (univ ×ˢ Icc t U) := hJ.2.1
    change ContinuousOn (f ∘ k) (Icc t U)
    exact hc.comp hmap.continuousOn (hMap y)
  have hG (y : Amb n) : IntervalIntegrable (fun l => G l y) volume t U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htU]
    exact hComp y
  funext y
  change scaleAverage (fun l => saturatedScale s U heatCutoff D l y) t = _
  apply scaleAverage_split ht htU (hG y)
  · intro l hl
    change saturatedScale s U heatCutoff D l y/l^97 = G l y
    have hde : D l y = H l y := actualScaleInput_eq hn p h hε b u q ⟨ht.trans hl.1,hl.2⟩
    rw [saturatedScale,ite_eq_left hl.2,hde]
    rfl
  · intro l hl
    change saturatedScale s U heatCutoff D l y = _
    rw [saturatedScale,ite_eq_right hl.not_ge]

end YauGap.Moving
