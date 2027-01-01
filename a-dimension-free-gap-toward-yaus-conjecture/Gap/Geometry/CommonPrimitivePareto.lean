module

public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Angular.CommonPrimitiveComparison
public import Gap.Moving.ParetoPrimitive

/-! # Truncated common heat primitive dominated by the actual cumulative scale -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1150000 in
theorem actual_common_early_density_pareto (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C : ℝ} (ht : 0 < t) (hC : 0 < C) (htU : 2*t ≤ S.U)
    (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hv : S.scale t x ≤ C*s) :
    movingPareto (fun z => ∫⁻ l in Ioo 0 (min (z*t) (cutoffTime t)), ENNReal.ofReal (S.density l x)) ≤
      ENNReal.ofReal (scalePrimitive S.scale t x) := by
  let m l := saturatedScale s S.U heatCutoff S.density l x
  let R := Iio (cutoffTime t)
  let F := R.indicator (fun l => ENNReal.ofReal (S.density l x))
  obtain ⟨hdM,hdP,_,_⟩ := S.density_measurable_bounded hs hx
  have hm : Measurable m := by
    have hCeil : Measurable (scaleCeiling s) := by unfold scaleCeiling; fun_prop
    unfold m saturatedScale
    exact Measurable.ite measurableSet_Iic
      (hCeil.mul (heatCutoff_smooth.continuous.measurable.comp ((measurable_id.mul hdM).div hCeil))) hCeil
  have hm₀ (l : ℝ) (hl : 0 < l) : 0 ≤ m l := by
    by_cases hU : l ≤ S.U
    · dsimp only [m,saturatedScale]
      rw [ite_eq_left hU]
      have hCeil := (scaleCeiling_pos hs hl).le
      exact mul_nonneg hCeil (heatCutoff_nonneg (div_nonneg (mul_nonneg hl.le (hdP l hl)) hCeil))
    · simpa only [m,saturatedScale,ite_eq_right hU] using (scaleCeiling_pos hs hl).le
  have hMi (r : ℝ) (hr : 0 < r) : IntegrableOn (fun l => m l/l^97) (Ioi r) :=
    saturatedScale_integrable hs hdP hdM hr
  have hF : Measurable F := hdM.ennreal_ofReal.indicator measurableSet_Iio
  have he (z : ℝ) : (∫⁻ l in Ioo 0 (min (z*t) (cutoffTime t)), ENNReal.ofReal (S.density l x)) =
      ∫⁻ l in Ioo 0 (z*t), F l := by
    have hR : R ∩ Ioo 0 (z*t) = Ioo 0 (min (z*t) (cutoffTime t)) := by
      ext l
      simp only [R,mem_inter_iff,mem_Iio,mem_Ioo,lt_min_iff]
      tauto
    unfold F
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hR]
  simp_rw [he]
  rw [movingPareto_primitive ht hF]
  have hMel := scaleAverage_primitive_lintegral hm hm₀ hMi ht
  have hInt : IntegrableOn (fun l => S.scale l x/l) (Ioo 0 t) :=
    (actual_common_primitive_bounds S hs ht htU hx).1
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun l => S.scale l x/l :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl =>
    div_nonneg (S.temporal hs hx hl.1 (by linarith only [hl.2,htU])).1.le hl.1.le
  change (∫⁻ r in Ioo 0 t,ENNReal.ofReal (S.scale r x/r)) =
      ∫⁻ l in Ioi 0, ENNReal.ofReal (timeKernel t l*m l/l) at hMel
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hg₀] at hMel
  change ENNReal.ofReal (scalePrimitive S.scale t x) = _ at hMel
  rw [hMel]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  by_cases hR : l ∈ R
  · have hl₂ : l ∈ Ioc 0 (2*cutoffTime t) :=
      ⟨hl,hR.le.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (by norm_num))⟩
    have hmE : m l = l*S.density l x :=
      (actual_common_central_early_linear S hs ht hC htU hCut htSmall hSmall hx hv l hl₂).2
    have hK : 0 ≤ timeKernel t l := by
      rcases le_total l t with hlt|hlt
      · rw [timeKernel_eq_one hl hlt]
        norm_num
      · rw [timeKernel_eq_power ht.le hl hlt]
        positivity
    rw [show F l = ENNReal.ofReal (S.density l x) from indicator_of_mem hR _,
      ← ENNReal.ofReal_mul hK,hmE,show timeKernel t l*(l*S.density l x)/l =
        timeKernel t l*S.density l x by field_simp [hl.ne']]
  · rw [show F l = 0 from indicator_of_notMem hR _,mul_zero]
    exact zero_le

end YauGap.Geometry
