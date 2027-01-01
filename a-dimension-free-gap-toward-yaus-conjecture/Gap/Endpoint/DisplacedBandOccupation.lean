module

public import Gap.Core.Comparison.LogTime
public import Gap.Core.Transport.Local

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Geometry Moving Selection Comparison Transport Heat
open scoped ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem distance_from_band_le_abs {lo hi u v : ℝ} (hv : v ∈ Icc lo hi) :
    logBandDistance lo hi u ≤ |v-u| := by
  unfold logBandDistance
  exact max_le (abs_nonneg _) (max_le
    ((sub_le_sub_right hv.1 u).trans (le_abs_self _))
    ((sub_le_sub_left hv.2 u).trans (by rw [abs_sub_comm]; exact le_abs_self _)))

/-- Pointwise positive heat transport of the actual moving band has a
Gaussian occupation envelope. The heat time can be any positive
multiple of the reference band time, including multiples above one. -/
theorem CommonPhysicalSources.displaced_band_envelope (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {c C t z : ℝ} (hc : 0 < c) (_hcc : c ≤ C)
    (ht : 0 < t) (htU : 2*t ≤ Q.U) (hz : 0 < z)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (roundTransition n (z*t) x) (centralBand c C s Q.scale t) ≤
      ENNReal.ofReal (2*Real.exp (-((max 0 (distBand c C s Q.scale t x-240000*z))^2/(7680000*z)))) := by
  let d := distBand c C s Q.scale t x
  let S := centralBand c C s Q.scale t
  let r := z*t
  let μ := roundTransition n r x
  have hr : 0 < r := mul_pos hz ht
  letI : IsProbabilityMeasure μ := roundTransition_probability hn hr hx
  have hsS : MeasurableSet S := band_measurable Q hs.le c C t
  by_cases hd : d ≤ 240000*z
  · change μ S ≤ ENNReal.ofReal (2*Real.exp (-((max 0 (d-240000*z))^2/(7680000*z))))
    rw [max_eq_left (sub_nonpos.mpr hd)]
    norm_num
    exact (prob_le_one : μ S ≤ 1).trans (by norm_num)
  · have hd₀ : 0 < d := (mul_pos (by norm_num : (0:ℝ) < 240000) hz).trans (lt_of_not_ge hd)
    let g := Real.log ∘ Q.scale t
    let U := {y | d/2 < |g y-g x|}
    have hU : MeasurableSet U :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((Real.measurable_log.comp ((Q.scale_joint_measurable hs.le).comp
          (measurable_const.prodMk measurable_id))).sub measurable_const))
    have hDom : ∀ᵐ y ∂μ, y ∈ S → y ∈ U := by
      filter_upwards [roundTransition_support n r x] with y hy hyS
      have hyV : 0 < Q.scale t y := (Q.temporal hs hy ht htU).1
      have hLog : g y ∈ Icc (Real.log (c*s)) (Real.log (C*s)) :=
        ⟨Real.log_le_log (mul_pos hc hs) hyS.1,Real.log_le_log hyV hyS.2⟩
      have he : d ≤ |g y-g x| := distance_from_band_le_abs hLog
      exact (show d/2 < d by linarith only [hd₀]).trans_le he
    have hReq : 120000*r/t ≤ d/2 := by
      rw [show 120000*r/t = 120000*z by unfold r; field_simp [ht.ne']]
      linarith only [lt_of_not_ge hd]
    have hT := Q.log_displacement hs ht htU hr hReq hx
    have hToR := roundTransition_real_apply hn hr hx hU
    have hμU : μ U ≠ ⊤ := (prob_le_one : μ U ≤ 1).trans_lt ENNReal.one_lt_top |>.ne
    have hTail : μ U ≤ ENNReal.ofReal (2*Real.exp (-((d/2)^2*t)/(1920000*r))) := by
      rw [← ENNReal.ofReal_toReal hμU,hToR]
      exact ENNReal.ofReal_le_ofReal hT
    refine (measure_mono_ae hDom).trans (hTail.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hNum : (max 0 (d-240000*z))^2 ≤ d^2 := pow_le_pow_left₀ (le_max_left _ _)
      (max_le hd₀.le (sub_le_self _ (mul_nonneg (by norm_num) hz.le))) 2
    have he : -((d/2)^2*t)/(1920000*r) = -(d^2/(7680000*z)) := by
      unfold r
      field_simp [ht.ne',hz.ne']
      norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hNum (by positivity)))) (by norm_num)

/-- The displaced-band occupation is polynomial in the heat-time
multiple, with no dependence on the dimensions or small scales. -/
theorem CommonPhysicalSources.displaced_band_occupation (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {c C T z : ℝ} (hc : 0 < c) (hcc : c ≤ C)
    (hT : 0 < T) (hTU : 2*T ≤ Q.U) (hz : 1 ≤ z)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, (roundTransition n (z*t) x) (centralBand c C s Q.scale t) ∂logTime T) ≤
      ENNReal.ofReal (2*Real.exp 2 * (20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)) *
        240001 * 15360001^2 * z^3) := by
  let r := (7680000*z)⁻¹
  let a := 240000*z
  let L := 20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2)
  let V t := ENNReal.ofReal (Real.exp (-(r*(max 0 (distBand c C s Q.scale t x-a))^2)))
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hV : (∫⁻ t, V t ∂logTime T) ≤ ENNReal.ofReal
      (Real.exp (2*r)*L*(1+a)*(1+2/r)/(1-Real.exp (-r/2))) := by
    rw [logTime_formula hT]
    exact common_occupation Q hs hc hcc hT hTU hr ha hx
  have hPoint : ∀ᵐ t ∂logTime T,
      (roundTransition n (z*t) x) (centralBand c C s Q.scale t) ≤ (2:ℝ≥0∞)*V t := by
    filter_upwards [
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 T)))] with t ht
    have htU : 2*t ≤ Q.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    refine (Q.displaced_band_envelope hs hc hcc ht.1 htU hz₀ hx).trans_eq ?_
    unfold V r a
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 2
    ring
  apply (lintegral_mono_ae hPoint).trans
  rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply (mul_le_mul' le_rfl hV).trans
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have hL : 0 ≤ L := by
    have := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold L
    positivity
  have hr₁ : r ≤ 1 := (inv_le_one_of_one_le₀ (show 1 ≤ 7680000*z by linarith only [hz]))
  have he : Real.exp (2*r) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith only [hr₁])
  have hA : 1+a ≤ 240001*z := by unfold a; linarith only [hz]
  have hR : 1+2/r ≤ 15360001*z := by
    have hEq : 2/r = 15360000*z := by unfold r; simp [div_eq_mul_inv] <;> ring
    rw [hEq]
    linarith only [hz]
  have hDen : 0 < 1-Real.exp (-r/2) := by
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)
    linarith only [hr]
  have hRec : (1-Real.exp (-r/2))⁻¹ ≤ 1+2/r := by
    have hP := Real.add_one_le_exp (r/2)
    have hP' : Real.exp (-r/2) ≤ (1+r/2)⁻¹ := by
      rw [show -r/2 = -(r/2) by ring,Real.exp_neg]
      apply (inv_le_inv₀ (Real.exp_pos _) (show 0 < 1+r/2 by positivity)).mpr
      linarith only [hP]
    rw [← one_div]
    apply (div_le_iff₀ hDen).mpr
    have hP'' := mul_le_mul_of_nonneg_left hP' (show 0 ≤ 1+2/r by positivity)
    have hE : (1+2/r)*(1-(1+r/2)⁻¹) = 1 := by
      field_simp [hr.ne',show 1+r/2 ≠ 0 by positivity] <;> ring
    nlinarith only [hP'',hE]
  rw [div_eq_mul_inv]
  have hProd₀ := mul_le_mul he (le_rfl : L ≤ L) hL (Real.exp_pos _).le
  have hProd₁ := mul_le_mul hProd₀ hA (by positivity) (by positivity)
  have hProd₂ := mul_le_mul hProd₁ hR (by positivity) (by positivity)
  have hProd₃ := mul_le_mul hProd₂ (hRec.trans hR) (inv_nonneg.mpr hDen.le) (by positivity)
  exact (mul_le_mul_of_nonneg_left hProd₃ (by norm_num)).trans_eq (by ring)

end YauGap.Endpoint
