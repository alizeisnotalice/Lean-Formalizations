module

public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Moving.ActualCentralLinear

/-! # The actual common scale is linear up to the physical early heat cutoff -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_raw_scale_small_ceiling (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {l : ℝ} (hl : 0 < l) (hlU : l ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hSmall : S.scale l x ≤ scaleCeiling s l/(2^52 : ℝ)) :
    l*S.density l x/scaleCeiling s l < 1/2 ∧
      saturatedScale s S.U heatCutoff S.density l x = l*S.density l x := by
  obtain ⟨hm,hPos,_,_⟩ := S.density_measurable_bounded hs hx
  have hMono (r : ℝ) (hr : r ∈ Icc l S.U) : l*S.density l x ≤ r*S.density r x :=
    (le_mul_of_one_le_left (mul_nonneg hl.le (hPos l hl))
      (Real.one_le_rpow ((one_le_div hl).mpr hr.1) (by norm_num : (0:ℝ) ≤ 199/400))).trans
        (S.density_growth hs.le hx hl hr.1 hr.2)
  have hraw := movingScale_raw_le_of_small_ceiling hs hPos hm hl hlU hMono hSmall
  let c := scaleCeiling s l
  have hc : 0 < c := scaleCeiling_pos hs hl
  have hRat : l*S.density l x/c < 1/2 := by
    apply (div_lt_iff₀ hc).2
    have h := hraw.trans (mul_le_mul_of_nonneg_left hSmall (by norm_num : (0:ℝ) ≤ 3/2))
    change l*S.density l x ≤ 3/2*(c/(2^52 : ℝ)) at h
    norm_num at h
    linarith only [h,hc]
  refine ⟨hRat,?_⟩
  rw [saturatedScale,ite_eq_left hlU]
  change c*heatCutoff (l*S.density l x/c) = _
  rw [heatCutoff_eq_id (div_nonneg (mul_nonneg hl.le (hPos l hl)) hc.le) hRat.le,mul_div_cancel₀ _ hc.ne']

theorem actual_common_scale_time_upper (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    S.scale l x ≤ S.scale t x*(l/t)^96 := by
  obtain ⟨hm,hPos,_,_⟩ := S.density_measurable_bounded hs hx
  let m r := saturatedScale s S.U heatCutoff S.density r x
  let F r := m r/r^97
  have hFm : IntegrableOn F (Ioi t) := saturatedScale_integrable hs hPos hm ht
  have hF₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] F :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun r hr => by
      have hr₀ : 0 < r := ht.trans hr
      have hc := (scaleCeiling_pos hs hr₀).le
      have hm₀ : 0 ≤ m r := by
        unfold m saturatedScale
        split
        · exact mul_nonneg hc (heatCutoff_nonneg (div_nonneg (mul_nonneg hr₀.le (hPos r hr₀)) hc))
        · exact hc
      exact div_nonneg hm₀ (pow_nonneg hr₀.le _)
  have h := setIntegral_mono_set hFm hF₀ (Filter.Eventually.of_forall (Ioi_subset_Ioi htl))
  change 96*l^96*(∫ r in Ioi l,F r) ≤ (96*t^96*(∫ r in Ioi t,F r))*(l/t)^96
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp [ht.ne']
  <;> ring

set_option maxHeartbeats 1300000 in
theorem actual_common_central_early_linear (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C : ℝ} (ht : 0 < t) (hC : 0 < C) (htU : 2*t ≤ S.U)
    (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hv : S.scale t x ≤ C*s) :
    ∀ l ∈ Ioc 0 (2*cutoffTime t),
      S.scale l x ≤ scaleCeiling s l/(2^52 : ℝ) ∧
      saturatedScale s S.U heatCutoff S.density l x = l*S.density l x := by
  intro l hl
  have hlU : 2*l ≤ S.U := by linarith only [hl.2,hCut]
  have hvt : S.scale t x ≤ scaleCeiling s t/(2^52 : ℝ) := by
    apply hv.trans
    unfold scaleCeiling
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).2
    apply (le_div_iff₀ (pow_pos ht 48)).2
    have h := mul_le_mul_of_nonneg_right htSmall hs.le
    nlinarith only [h]
  have hvl : S.scale l x ≤ scaleCeiling s l/(2^52 : ℝ) := by
    rcases le_total l t with hlt | htl
    · exact S.scale_small_earlier hs hx htU hvt l ⟨hl.1,hlt⟩
    · have hE := actual_common_scale_time_upper S hs ht htl hx
      have hZ := div_pos hl.1 ht
      apply (hE.trans (mul_le_mul_of_nonneg_right hv (pow_nonneg hZ.le 96))).trans
      unfold scaleCeiling
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).2
      apply (le_div_iff₀ (pow_pos hl.1 48)).2
      have hP := pow_le_pow_left₀ hl.1.le hl.2 144
      have hT : (cutoffTime t)^144 = t^132 := by
        rw [cutoffTime,← Real.rpow_natCast,← Real.rpow_mul ht.le]
        norm_num
      rw [mul_pow,hT] at hP
      have hp' : l^144/t^96 ≤ (2^144 : ℝ)*t^36 := by
        apply (div_le_iff₀ (pow_pos ht 96)).2
        rwa [mul_assoc,← pow_add]
      have he : (C*s*(l/t)^96)*(2^52 : ℝ)*l^48 = C*s*(2^52 : ℝ)*(l^144/t^96) := by
        rw [div_pow]
        field_simp [ht.ne']
      rw [he]
      refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_right hSmall hs.le
      have he' : C*s*(2^52 : ℝ)*((2^144 : ℝ)*t^36) = (C*(2^196 : ℝ)*t^36)*s := by ring
      rw [he']
      simpa only [one_mul] using h
  exact ⟨hvl,(actual_common_raw_scale_small_ceiling S hs hl.1 (by linarith only [hl.1,hlU]) hx hvl).2⟩

end YauGap.Geometry
