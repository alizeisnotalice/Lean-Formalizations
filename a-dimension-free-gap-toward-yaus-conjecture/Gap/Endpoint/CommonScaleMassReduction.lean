module

public import Gap.Endpoint.CommonSpatialJets
public import Gap.Moving.ScaleCalculus
public import Gap.Moving.ScaleRates

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Heat
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem heatCutoff_le_id_positive {r : ℝ} (hr : 0 ≤ r) : heatCutoff r ≤ r := by
  unfold heatCutoff
  have hMono := intervalIntegral.integral_mono_on hr
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) 0 r)
    (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => sub_le_self _ (Real.smoothTransition.nonneg _))
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] using hMono

/-- On its central band, the common scale is paid by the genuinely
moving heat densities. The artificial ceiling is made smaller than
half the lower band level by a dimension-free small-time condition. -/
theorem CommonPhysicalSources.band_volume_pointwise_reduction
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) {c T t : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hTU : T ≤ Q.U)
    (hTail : (2/3:ℝ)*(T^96/Q.U^144) ≤ c/2)
    (ht : t ∈ Ioc 0 T) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hBand : c*s ≤ Q.scale t x) :
    c*s/(2*t) ≤ ∫ z in Ioi (1:ℝ), 96*Q.density (z*t) x/z^96 := by
  let m l := saturatedScale s Q.U heatCutoff Q.density l x
  let F l := m l/l^97
  let G l := Q.density l x/l^96
  let H := (Ioi Q.U).indicator (fun l => scaleCeiling s l/l^97)
  obtain ⟨hM,hNon,_,B,hB,hBound⟩ := Q.density_measurable_bounded hs hx
  have hFx : IntegrableOn F (Ioi t) :=
    saturatedScale_integrable hs hNon hM ht.1
  have hGx : IntegrableOn G (Ioi t) := by
    have hInt : IntegrableOn (fun l : ℝ => B*l ^ (-96 : ℝ)) (Ioi t) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-96:ℝ) < -1) ht.1).const_mul B
    apply hInt.mono' ((hM.div (measurable_id.pow_const _)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl₀ := ht.1.trans (mem_Ioi.mp hl)
    have hD : Q.density l x ≤ B := by
      by_cases hL : l ∈ Ioc 0 Q.U
      · exact hBound l hL
      · rw [CommonPhysicalSources.density,ite_eq_right hL]
        exact hB
    change ‖Q.density l x/l^96‖ ≤ B*l^(-96:ℝ)
    rw [Real.norm_of_nonneg (div_nonneg (hNon l hl₀) (pow_nonneg hl₀.le _)),
      show l ^ (-96 : ℝ) = (l^96)⁻¹ by rw [Real.rpow_neg hl₀.le]; norm_num]
    exact mul_le_mul_of_nonneg_right hD (inv_nonneg.mpr (pow_nonneg hl₀.le _))
  have hHfull : IntegrableOn (fun l => scaleCeiling s l/l^97) (Ioi Q.U) := scaleCeiling_integrable Q.U_pos
  have hHx : IntegrableOn H (Ioi t) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hHfull |>.integrableOn
  have hPoint : F ≤ᵐ[volume.restrict (Ioi t)] G+H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl₀ := ht.1.trans (mem_Ioi.mp hl)
    have hCeil := scaleCeiling_pos hs hl₀
    change m l/l^97 ≤ Q.density l x/l^96+H l
    by_cases hLU : l ≤ Q.U
    · rw [show H l = 0 from indicator_of_notMem (not_lt.mpr hLU) _,add_zero]
      have hMle : m l ≤ l*Q.density l x := by
        unfold m saturatedScale
        rw [ite_eq_left hLU]
        exact (mul_le_mul_of_nonneg_left (heatCutoff_le_id_positive (by positivity [hNon l hl₀])) hCeil.le).trans_eq
          (by field_simp [hCeil.ne'])
      exact (div_le_div_of_nonneg_right hMle (pow_nonneg hl₀.le _)).trans_eq (by field_simp [hl₀.ne'])
    · rw [show H l = scaleCeiling s l/l^97 from indicator_of_mem (lt_of_not_ge hLU) _,
        show m l = scaleCeiling s l by simp [m,saturatedScale,hLU]]
      exact le_add_of_nonneg_left (div_nonneg (hNon l hl₀) (pow_nonneg hl₀.le _))
  have hU : t ≤ Q.U := ht.2.trans hTU
  have heTail : (∫ l in Ioi t, H l) = s/(144*Q.U^144) := by
    rw [show (∫ l in Ioi t, H l) = ∫ l in Ioi Q.U, scaleCeiling s l/l^97 by
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hU)]]
    have h := scaleAverage_ceiling (s := s) Q.U_pos
    change 96*Q.U^96*(∫ l in Ioi Q.U, scaleCeiling s l/l^97) = 2/3*scaleCeiling s Q.U at h
    rw [scaleCeiling] at h
    apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (pow_ne_zero _ Q.U_pos.ne')))
    rw [h]
    field_simp [Q.U_pos.ne']
    norm_num
  have hSum := integral_mono_ae hFx (hGx.add hHx) hPoint
  change (∫ l in Ioi t, F l) ≤ ∫ l in Ioi t, G l+H l at hSum
  rw [integral_add hGx hHx,heTail] at hSum
  have hTail' : 96*t^96*(s/(144*Q.U^144)) ≤ c*s/2 := by
    have hNum := pow_le_pow_left₀ ht.1.le ht.2 96
    have hF := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum (pow_nonneg Q.U_pos.le 144))
      (by norm_num : (0:ℝ) ≤ 2/3)
    have hFs := mul_le_mul_of_nonneg_right (hF.trans hTail) hs.le
    convert hFs using 1 <;> ring
  have hBoundScale : Q.scale t x ≤ 96*t^96*(∫ l in Ioi t, G l)+c*s/2 := by
    change 96*t^96*(∫ l in Ioi t, F l) ≤ _
    calc
      _ ≤ (96*t^96)*((∫ l in Ioi t, G l)+s/(144*Q.U^144)) :=
        mul_le_mul_of_nonneg_left hSum (by positivity [ht.1])
      _ = (96*t^96)*(∫ l in Ioi t, G l)+96*t^96*(s/(144*Q.U^144)) := by ring
      _ ≤ _ := add_le_add le_rfl hTail'
  have hConvert : 96*t^96*(∫ l in Ioi t, G l) =
      t * ∫ z in Ioi (1:ℝ), 96*Q.density (z*t) x/z^96 := by
    have h := scaleAverage_changeVariables (fun l => l*Q.density l x) ht.1
    have hLeft : (∫ l in Ioi t, l*Q.density l x/l^97) = ∫ l in Ioi t, G l := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro l hl
      change l*Q.density l x/l^97 = Q.density l x/l^96
      field_simp [(ht.1.trans (mem_Ioi.mp hl)).ne']
    have hRight : (∫ z in Ioi (1:ℝ), 96*((z*t)*Q.density (z*t) x)/z^97) =
        ∫ z in Ioi (1:ℝ), t*(96*Q.density (z*t) x/z^96) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      field_simp [(zero_lt_one.trans (mem_Ioi.mp hz)).ne']
    unfold scaleAverage at h
    rw [hLeft,hRight,integral_const_mul] at h
    exact h
  rw [hConvert] at hBoundScale
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) ht.1)).mpr
  linarith only [hBoundScale,hBand]

end YauGap.Endpoint
