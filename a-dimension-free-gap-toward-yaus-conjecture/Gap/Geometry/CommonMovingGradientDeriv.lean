module

public import Gap.Geometry.CommonScaleGradientTime
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Moving.ActualActiveGradient

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem common_moving_gradient_hasDerivAt (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t < S.U) (x : Amb n) :
    let m := activeSaturation s S.raw
    HasDerivAt (fun l => gradS (S.scale l) x)
      ((96/t) • (gradS (S.scale t) x-gradS (m t) x)) t := by
  let U := S.U
  let H := S.raw
  let v := S.scale
  let m := activeSaturation s H
  let G := fun l y => m l y/l^97
  let f := fun l => gradS (G l) x
  have ht₂ : t/2 ≤ U := (div_le_self ht.le (by norm_num)).trans htU.le
  have hJ := S.cutoff_jets hs (half_pos ht)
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
    have he := actual_common_scale_gradient_formula S hs hr hru.le x
    change gradS (v r) x = (96*r^96) • (∫ l in r..U, f l) at he
    dsimp only [F]
    rw [hIt r ⟨hrl.le,hru.le⟩,← he]
  have h₁ := h₀.congr_of_eventuallyEq hF.symm
  change HasDerivAt (fun l => gradS (v l) x) _ t
  convert h₁ using 1
  have htI : t ∈ Icc (t/2) U := ⟨(half_lt_self ht).le,htU.le⟩
  rw [hEx t htI,hIt t htI]
  have hMsm := (S.raw_jets hs.le ht).1 t ⟨le_rfl,htU.le⟩
  have hm : ContDiff ℝ ∞ (m t) := by
    dsimp only [m,activeSaturation,movingRawWeight]
    exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hMsm).div_const _))
  have hEq : f t = (t^97)⁻¹ • gradS (m t) x := by
    dsimp only [f]
    rw [show G t = (t^97)⁻¹ • m t from funext fun y => by simp only [G,Pi.smul_apply,smul_eq_mul]; ring,
      congrFun (gradS_smul _ hm) x,Pi.smul_apply]
  have hv := actual_common_scale_gradient_formula S hs ht htU.le x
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

theorem common_active_saturation_gradient (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {l : ℝ} (hl : 0 < l) (hlU : l ≤ S.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hSmall : S.scale l x ≤ scaleCeiling s l/(2^52:ℝ)) :
    gradS (activeSaturation s S.raw l) x = l • gradS (S.raw l) x := by
  have hC := scaleCeiling_pos hs hl
  have hR := S.raw_eq_density ⟨hl,hlU⟩
  have hPos := S.raw_pos hs hx ⟨hl,hlU⟩
  have h := (actual_common_raw_scale_small_ceiling S hs hl hlU hx hSmall).1
  rw [← hR] at h
  have hsmooth := (S.raw_jets hs.le hl).1 l ⟨le_rfl,hlU⟩
  have hCont : Continuous (fun y => l*S.raw l y/scaleCeiling s l) := by
    exact (hsmooth.continuous.const_mul l).div_const _
  have he : activeSaturation s S.raw l =ᶠ[𝓝 x] l • S.raw l := by
    filter_upwards [hCont.continuousAt.eventually (gt_mem_nhds h),
      hsmooth.continuous.continuousAt.eventually (lt_mem_nhds hPos)] with y hy hy₀
    change scaleCeiling s l*heatCutoff (l*S.raw l y/scaleCeiling s l) = l*S.raw l y
    rw [heatCutoff_eq_id (div_nonneg (mul_nonneg hl.le hy₀.le) hC.le) hy.le,mul_div_cancel₀ _ hC.ne']
  unfold gradS gradient
  rw [he.fderiv_eq]
  change gradS (l • S.raw l) x = l • gradS (S.raw l) x
  exact congrFun (gradS_smul l hsmooth) x

end YauGap.Geometry
