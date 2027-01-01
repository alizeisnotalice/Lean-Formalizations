module

public import Gap.Angular.AngularParetoBoundary
public import Gap.Moving.ActualAngularTailBudget
public import Gap.Moving.ActualCutoffAngleSource

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ G W H J : Amb n → ℝ} {A : Amb n → End n}

/-- The positive rotation-angle average splits at the genuine heat
cutoff. On the kept times only the omitted endpoint charge is paid. -/
theorem pareto_angular_cutoff_le (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {t L : ℝ} (ht : 0 < t) (hL : t ≤ L)
    (hG : Charge G) (hW : Charge W) (hH : Charge H) (hJ : Charge J) (hSplit : W = H+J) :
    let I (f : Amb n → ℝ) l := RoundNormal.angularI n hn ρ A l (G ∘ radial n) (f ∘ radial n)
    movingPareto (fun z => ENNReal.ofReal (I W (z*t))) ≤
      movingPareto (fun z => ENNReal.ofReal (I H (min (z*t) L)))+
      (∫⁻ l in Ioc t L, ENNReal.ofReal (movingHeatTimeDensity t l*I J l))+
      (∫⁻ l in Ioi L, ENNReal.ofReal (movingHeatTimeDensity t l*I W l)) := by
  let I (f : Amb n → ℝ) l := RoundNormal.angularI n hn ρ A l (G ∘ radial n) (f ∘ radial n)
  let P (z : ℝ) := ENNReal.ofReal (96/z^97)
  let K l := ENNReal.ofReal (movingHeatTimeDensity t l)
  let X f l := ENNReal.ofReal (I f l)
  let B z := X H (min (z*t) L)
  let U := (Ioc t L).indicator (X J)
  let V := (Ioi L).indicator (X W)
  have hXm {f : Amb n → ℝ} (hf : Charge f) : Measurable (X f) := by
    have hF : Measurable (Function.uncurry (fun _ : Unit => G)) := hG.meas.comp measurable_snd
    have hJ : Measurable (Function.uncurry (fun _ : Unit => f)) := hf.meas.comp measurable_snd
    have hm := (physical_angular_boundary_borel hn h hF hJ).comp ((measurable_const (a := ())).prodMk measurable_id)
    have he : (fun l => physicalAngularBoundary hn ρ A l G f) = I f :=
      funext (fun l => physicalAngularBoundary_eq_angularI hn p h l hG hf)
    exact ENNReal.measurable_ofReal.comp (he ▸ hm)
  have hPm : Measurable P := (measurable_const.div (measurable_id.pow_const 97)).ennreal_ofReal
  have hKm : Measurable K := by unfold K movingHeatTimeDensity; fun_prop
  have hU : Measurable U := (hXm hJ).indicator measurableSet_Ioc
  have hV : Measurable V := (hXm hW).indicator measurableSet_Ioi
  have hB : Measurable B := (hXm hH).comp ((measurable_id.mul_const _).min measurable_const)
  have hPt (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : X W (z*t) ≤ B z+U (z*t)+V (z*t) := by
    have hzt : t < z*t := by simpa only [one_mul] using (mul_lt_mul_iff_of_pos_right ht).2 hz
    have hL₀ : 0 < z*t := ht.trans hzt
    by_cases hzL : z*t ≤ L
    · have hU₀ : z*t ∈ Ioc t L := ⟨hzt,hzL⟩
      have hV₀ : z*t ∉ Ioi L := not_lt_of_ge hzL
      unfold B U V X
      rw [min_eq_left hzL,indicator_of_mem hU₀,indicator_of_notMem hV₀,add_zero]
      unfold I
      rw [angularI_split_right hn p h hL₀ hG hW hH hJ hSplit,
        ENNReal.ofReal_add (actual_angles_le_scalar hn p h hL₀ hG hH).1.1
          (actual_angles_le_scalar hn p h hL₀ hG hJ).1.1]
    · have hU₀ : z*t ∉ Ioc t L := fun hz' => hzL hz'.2
      have hV₀ : z*t ∈ Ioi L := lt_of_not_ge hzL
      unfold U V
      rw [indicator_of_mem hV₀,indicator_of_notMem hU₀,add_zero]
      exact le_add_of_nonneg_left bot_le
  have hUExact : movingPareto (fun z => U (z*t)) =
      ∫⁻ l in Ioc t L, ENNReal.ofReal (movingHeatTimeDensity t l*I J l) := by
    rw [movingPareto_physical_time ht hU]
    have he : (fun l => K l*U l) = (Ioc t L).indicator (fun l => K l*X J l) := by
      funext l
      by_cases hl : l ∈ Ioc t L
      · unfold U
        rw [indicator_of_mem hl,indicator_of_mem hl]
      · unfold U
        rw [indicator_of_notMem hl,indicator_of_notMem hl,mul_zero]
    change (∫⁻ l in Ioi t,K l*U l) = _
    rw [he,lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc t L ⊆ Ioi t from fun _ hl => hl.1)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (s := Ioc t L) measurableSet_Ioc] with l hl
    have hl₀ : 0 < l := ht.trans hl.1
    exact (ENNReal.ofReal_mul (by unfold movingHeatTimeDensity; positivity)).symm
  have hVExact : movingPareto (fun z => V (z*t)) =
      ∫⁻ l in Ioi L, ENNReal.ofReal (movingHeatTimeDensity t l*I W l) := by
    rw [movingPareto_physical_time ht hV]
    have he : (fun l => K l*V l) = (Ioi L).indicator (fun l => K l*X W l) := by
      funext l
      by_cases hl : l ∈ Ioi L
      · unfold V
        rw [indicator_of_mem hl,indicator_of_mem hl]
      · unfold V
        rw [indicator_of_notMem hl,indicator_of_notMem hl,mul_zero]
    change (∫⁻ l in Ioi t,K l*V l) = _
    rw [he,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hL)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (s := Ioi L) measurableSet_Ioi] with l hl
    have hl₀ : 0 < l := (ht.trans_le hL).trans hl
    exact (ENNReal.ofReal_mul (by unfold movingHeatTimeDensity; positivity)).symm
  change movingPareto (fun z => X W (z*t)) ≤ movingPareto B+_+_
  rw [← hUExact,← hVExact]
  calc
    _ ≤ ∫⁻ z in Ioi (1:ℝ), P z*B z+P z*U (z*t)+P z*V (z*t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [← mul_add,← mul_add]
      exact mul_le_mul_right (hPt z hz) _
    _ = _ := by
      let M := volume.restrict (Ioi (1:ℝ))
      have hMain : Measurable (fun z => P z*B z+P z*U (z*t)) :=
        (hPm.mul hB).add (hPm.mul (hU.comp (measurable_id.mul_const t)))
      have hLeft : Measurable (fun z => P z*B z) := hPm.mul hB
      change (∫⁻ z,P z*B z+P z*U (z*t)+P z*V (z*t) ∂M) = _
      rw [lintegral_add_left hMain (fun z => P z*V (z*t)),
        lintegral_add_left hLeft (fun z => P z*U (z*t))]
      rfl

end YauGap.Geometry
