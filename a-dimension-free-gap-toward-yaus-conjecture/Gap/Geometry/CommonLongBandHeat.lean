module

public import Gap.Endpoint.DisplacedBandOccupation
public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonLawMassBudget

/-! # Long common-band heat has the original Gaussian occupation envelope -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric YauGap.Endpoint YauGap.Moving YauGap.Transport YauGap.Selection YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem logBandDistance_lipschitz (a b x y : ℝ) :
    logBandDistance a b x ≤ logBandDistance a b y + |x-y| := by
  unfold logBandDistance
  have e₁ : a-x ≤ (a-y)+|x-y| := by linarith only [neg_abs_le (x-y)]
  have e₂ : x-b ≤ (y-b)+|x-y| := by linarith only [le_abs_self (x-y)]
  exact max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) (max_le
    (e₁.trans (add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _))
    (e₂.trans (add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) _)))

set_option maxHeartbeats 700000 in
theorem common_long_band_heat_gaussian (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C t z : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t) (htU : 2*t ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ := S.law.restrict (centralBand c C s S.scale t)
    let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (S.scale t x))
    measureHeat σ (z*t) x ≤ (144*C*Real.exp 1935000)*(s/t)*
      Real.exp (-((max 0 (d-240000*z))^2/(1000000000*z))) := by
  let σ := S.law.restrict (centralBand c C s S.scale t)
  let d (y : Amb n) := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (S.scale t y))
  let q := (z-1/2)*t
  let μ := roundTransition n q x
  let B := (48*C*Real.exp 1935000)*(s/t)
  let e := Real.exp (-((max 0 (d x-240000*z))^2/(1000000000*z)))
  let J y := measureHeat σ (t/2) y
  change measureHeat σ (z*t) x ≤ (144*C*Real.exp 1935000)*(s/t)*e
  rw [show (144*C*Real.exp 1935000)*(s/t) = 3*B by unfold B; ring]
  have hC := hc.trans_le hcc
  have hB : 0 ≤ B := by unfold B; positivity
  have hz₀ := zero_lt_one.trans_le hz
  have hq : 0 < q := mul_pos (by linarith only [hz]) ht
  let : IsProbabilityMeasure μ := roundTransition_probability hn hq hx
  let : IsFiniteMeasure S.law := ⟨by
    exact (S.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := roundTransition_support n q x
  have hJ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      J y ≤ B*Real.exp (-((d y)^2/245760000)) := by
    have hHalf : t/2 ∈ Ioc 0 t := ⟨half_pos ht,half_le_self ht.le⟩
    have h := S.restricted_band_heat hs hc hcc ht htU hSmall hHalf hy
    change J y ≤ _ at h
    have hd : t/(t/2)=2 := by field_simp [ht.ne']
    rw [hd] at h
    have hpow : (2:ℝ)^(51/100:ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show (51/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    change J y ≤ (24*C*Real.exp 1935000)*(s/t)*2^(51/100:ℝ)*Real.exp (-((d y)^2/245760000)) at h
    refine h.trans ?_
    unfold B
    calc
      _ ≤ (24*C*Real.exp 1935000)*(s/t)*2*Real.exp (-((d y)^2/245760000)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = _ := by ring
  have hJ₀ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 ≤ J y :=
    integral_nonneg_of_ae (hσ.mono fun u hu => (YauGap.Heat.kernel_positive hn (half_pos ht) hy hu).le)
  have hu : ∀ᵐ y ∂μ, J y ≤ B := hμ.mono fun y hy =>
    (hJ y hy).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))))
  have hI : Integrable J μ := by
    have hE : J = weightedHeatDensity (kernel n) σ (fun _ => 1) (t/2) := by
      funext y
      unfold J measureHeat weightedHeatDensity
      simp only [mul_one]
    have hJc : Continuous J := by
      rw [hE]
      exact (weightedHeatDensity_smooth hn hσ (half_pos ht) contDiff_const).continuous
    refine Integrable.of_bound hJc.aestronglyMeasurable B ?_
    filter_upwards [hμ,hu] with y hy hU using by rwa [Real.norm_of_nonneg (hJ₀ y hy)]
  have hSem : (∫ y,J y ∂μ) = measureHeat σ (z*t) x := by
    rw [show z*t = q+t/2 by unfold q; ring]
    exact measureHeat_semigroup hn hσ (half_pos ht) hq hx
  change measureHeat σ (z*t) x ≤ 3*B*e
  rw [← hSem]
  by_cases hNear : d x ≤ 240000*z
  · have he : e = 1 := by simp [e,max_eq_left (sub_nonpos.mpr hNear)]
    rw [he,mul_one]
    exact (integral_mono_ae hI (integrable_const _) hu).trans (by simp; linarith only [hB])
  let g := Real.log ∘ S.scale t
  let U := {y | d x/2 < |g y-g x|}
  have htU' : t ≤ S.U := by linarith only [ht,htU]
  have hv : Measurable (S.scale t) := (S.spatial hs ht htU' hx).2.2.1.continuous.measurable
  have hg : Measurable g := Real.measurable_log.comp hv
  have hSub : Measurable (fun y => g y-g x) := hg.sub_const _
  have hAbs : Measurable (fun y => |g y-g x|) := continuous_abs.measurable.comp hSub
  have hU : MeasurableSet U := measurableSet_lt measurable_const hAbs
  have hd₀ : 0 ≤ d x := le_max_left _ _
  have hFar (y : Amb n) (hy : y ∉ U) : d x/2 ≤ d y := by
    have hh := logBandDistance_lipschitz (Real.log (c*s)) (Real.log (C*s)) (g x) (g y)
    have he : |g x-g y| ≤ d x/2 := by rw [abs_sub_comm]; exact le_of_not_gt hy
    change d x ≤ d y+|g x-g y| at hh
    linarith only [he,hh]
  have hExp₁ : Real.exp (-((d x)^2/983040000)) ≤ e := by
    apply Real.exp_le_exp.mpr
    have hnum : (max 0 (d x-240000*z))^2 ≤ (d x)^2 := by
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le hd₀
        (sub_le_self _ (mul_nonneg (by norm_num) hz₀.le))) _
    have hden : (983040000:ℝ) ≤ 1000000000*z := by linarith only [hz]
    have hrat := (div_le_div_of_nonneg_right hnum (by positivity : (0:ℝ) ≤ 1000000000*z)).trans
      (div_le_div_of_nonneg_left (sq_nonneg (d x)) (by norm_num : (0:ℝ) < 983040000) hden)
    simpa only [neg_div] using neg_le_neg hrat
  have hSmallJ : ∀ᵐ y ∂μ, J y ≤ B*e+(U.indicator (fun _ => B)) y := by
    filter_upwards [hμ,hu] with y hy hU'
    by_cases hIn : y ∈ U
    · rw [indicator_of_mem hIn]
      exact hU'.trans (le_add_of_nonneg_left (mul_nonneg hB (Real.exp_pos _).le))
    · rw [indicator_of_notMem hIn,add_zero]
      have hPoly : (d x)^2 ≤ 4*(d y)^2 :=
        by nlinarith only [pow_le_pow_left₀ (div_nonneg hd₀ (by norm_num : (0:ℝ) ≤ 2)) (hFar y hIn) 2]
      refine (hJ y hy).trans (mul_le_mul_of_nonneg_left (?_ : Real.exp (-((d y)^2/245760000)) ≤ e) hB)
      refine (Real.exp_le_exp.mpr ?_).trans hExp₁
      apply neg_le_neg
      apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 983040000) (by norm_num : (0:ℝ) < 245760000)).mpr
      nlinarith only [hPoly]
  have hReq : 120000*q/t ≤ d x/2 := by
    rw [show 120000*q/t = 120000*(z-1/2) by unfold q; field_simp [ht.ne']]
    linarith only [lt_of_not_ge hNear]
  have hT := S.log_displacement hs ht htU hq hReq hx
  have hP := roundTransition_real_apply hn hq hx hU
  have hTail : (μ U).toReal ≤ 2*e := by
    rw [hP]
    refine hT.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hnum : (max 0 (d x-240000*z))^2 ≤ (d x)^2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le hd₀
        (sub_le_self _ (mul_nonneg (by norm_num) hz₀.le))) _
    have hqt : q/t = z-1/2 := by unfold q; field_simp [ht.ne']
    have hDen : 7680000*(q/t) ≤ 1000000000*z := by rw [hqt]; linarith only [hz]
    have hDen₀ : 0 < 7680000*(q/t) := by positivity
    have hh := (div_le_div_of_nonneg_right hnum (by positivity : (0:ℝ) ≤ 1000000000*z)).trans
      (div_le_div_of_nonneg_left (sq_nonneg (d x)) hDen₀ hDen)
    have heq : -((d x)^2/(7680000*(q/t))) = -((d x/2)^2*t)/(1920000*q) := by
      field_simp [hq.ne',ht.ne']
      <;> ring
    rw [← heq]
    simpa only [neg_div] using neg_le_neg hh
  have hCtrl : Integrable (fun y => B*e+(U.indicator (fun _ => B)) y) μ :=
    (integrable_const _).add ((integrable_const _).indicator hU)
  refine (integral_mono_ae hI hCtrl hSmallJ).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hU),integral_indicator hU]
  simp only [integral_const, Measure.real, MeasureTheory.measure_univ, ENNReal.toReal_one,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,smul_eq_mul,one_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hTail hB]

end YauGap.Geometry
