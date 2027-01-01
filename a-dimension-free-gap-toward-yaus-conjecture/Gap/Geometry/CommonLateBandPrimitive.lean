module

public import Gap.Geometry.CommonLongBandHeat
public import Gap.Geometry.CommonGaussianOccupation
public import Gap.Geometry.CommonBandKernelMeasurable
public import Gap.Geometry.CommonParetoMoment
public import Gap.Moving.ParetoPhysicalTime
public import Gap.Core.Comparison.CommonRow

/-! # Long-time part of the actual positive common-band primitive -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem common_long_band_endpoint_time (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T z : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ t := S.law.restrict (centralBand c C s S.scale t)
    (∫⁻ t, ENNReal.ofReal (z*t)*(∫⁻ y,positiveKernel n (z*t,x,y) ∂σ t) ∂logTime T) ≤
      ENNReal.ofReal ((144*C*Real.exp 1935000)*(commonGaussianOccupationConstant c C)*s*z^4) := by
  let Z t := Real.exp (-((max 0 (distBand c C s S.scale t x-240000*z))^2/(1000000000*z)))
  let σ t := S.law.restrict (centralBand c C s S.scale t)
  let D := 144*C*Real.exp 1935000
  let : IsFiniteMeasure S.law := ⟨by exact (S.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ (t : ℝ) : ∀ᵐ y ∂σ t, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hC := hc.trans_le hcc
  have hz₀ := zero_lt_one.trans_le hz
  have hD : 0 ≤ D := by unfold D; positivity
  change (∫⁻ t, ENNReal.ofReal (z*t)*(∫⁻ y,positiveKernel n (z*t,x,y) ∂σ t) ∂logTime T) ≤
    ENNReal.ofReal (D*(commonGaussianOccupationConstant c C)*s*z^4)
  have hPt : ∀ᵐ t ∂logTime T, ENNReal.ofReal (z*t)*(∫⁻ y,positiveKernel n (z*t,x,y) ∂σ t) ≤
      ENNReal.ofReal (D*s*z)*ENNReal.ofReal (Z t) := by
    filter_upwards [ae_time T] with t ht
    have htU : 2*t ≤ S.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hSmall' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ C*Real.exp 1920000*(2^52:ℝ) by positivity)).trans hSmall
    rw [lintegral_positiveKernel_eq hn (hσ t) (mul_pos hz₀ ht.1) hx,
      ← ENNReal.ofReal_mul (mul_nonneg hz₀.le ht.1.le),← ENNReal.ofReal_mul (by positivity : 0 ≤ D*s*z)]
    have h := common_long_band_heat_gaussian S hs hc hcc ht.1 htU hSmall' hz hx
    change measureHeat (σ t) (z*t) x ≤ D*(s/t)*Z t at h
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h
      (mul_nonneg hz₀.le ht.1.le)).trans_eq (by field_simp [ht.1.ne']))
  refine (lintegral_mono_ae hPt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hOcc : (∫⁻ t,ENNReal.ofReal (Z t) ∂logTime T) ≤
      ENNReal.ofReal (commonGaussianOccupationConstant c C*z^3) := by
    simpa only [Z,neg_div] using common_gaussian_occupation S hs hc hcc hT hTU hz hx
  refine (mul_le_mul_right hOcc _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D*s*z)]
  congr 1
  ring

set_option maxHeartbeats 1300000 in
theorem common_late_band_primitive_time (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ t := S.law.restrict (centralBand c C s S.scale t)
    (∫⁻ t,(∫⁻ l in Ioi t, ENNReal.ofReal (timeKernel t l)*(∫⁻ y,positiveKernel n (l,x,y) ∂σ t)) ∂logTime T) ≤
      ENNReal.ofReal ((144*C*Real.exp 1935000)*(commonGaussianOccupationConstant c C)*s/92) := by
  let σ t := S.law.restrict (centralBand c C s S.scale t)
  let μ := logTime T
  let ν := volume.restrict (Ioi (1:ℝ))
  let D := (144*C*Real.exp 1935000)*(commonGaussianOccupationConstant c C)*s
  let k z := ENNReal.ofReal (96/z^97)
  let P₀ (q : ℝ × ℝ × Amb n) := ∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂σ q.1
  let j (q : ℝ × ℝ) := (q.1,q.2,x)
  let P := P₀ ∘ j
  let F (t l : ℝ) := ENNReal.ofReal l*P (t,l)
  let Q (t z : ℝ) := F t (z*t)
  let a : ℝ≥0∞ := ENNReal.ofReal (1/96:ℝ)
  have hC := hc.trans_le hcc
  have hO := commonGaussianOccupationConstant_nonneg hc hcc
  have hD : 0 ≤ D := by unfold D; positivity
  have hJ : Measurable j :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hP₀ : Measurable P₀ := commonBand_positiveKernel_measurable S hs.le c C
  have hP : Measurable P := hP₀.comp hJ
  have hQ : Measurable (Function.uncurry Q) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.mul measurable_fst)).mul
      (hP.comp (measurable_fst.prodMk (measurable_snd.mul measurable_fst)))
  have hk : Measurable k := by unfold k; fun_prop
  have hB (t : ℝ) (ht : 0 < t) :
      (∫⁻ l in Ioi t, ENNReal.ofReal (timeKernel t l)*P (t,l)) =
        a*movingPareto (Q t) := by
    have hF : Measurable (F t) :=
      ENNReal.measurable_ofReal.mul (hP.comp (measurable_const.prodMk measurable_id))
    rw [movingPareto_physical_time ht hF]
    have hm : Measurable (fun l => ENNReal.ofReal (movingHeatTimeDensity t l)*F t l) := by
      have hK : Measurable (fun l => ENNReal.ofReal (movingHeatTimeDensity t l)) := by
        unfold movingHeatTimeDensity
        fun_prop
      exact hK.mul hF
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi t) measurableSet_Ioi] with l hl
    have hl₀ := ht.trans hl
    have hPos : 0 ≤ (1/96:ℝ)*movingHeatTimeDensity t l := by unfold movingHeatTimeDensity; positivity
    unfold F
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/96:ℝ)),
      ← ENNReal.ofReal_mul hPos]
    congr 2
    rw [timeKernel_eq_power ht.le hl₀ hl.le,movingHeatTimeDensity,div_pow]
    field_simp [hl₀.ne']
  change (∫⁻ t,(∫⁻ l in Ioi t, ENNReal.ofReal (timeKernel t l)*P (t,l)) ∂μ) ≤ ENNReal.ofReal (D/92)
  let Z (t : ℝ) := ∫⁻ l in Ioi t, ENNReal.ofReal (timeKernel t l)*P (t,l)
  have hL : (∫⁻ t,Z t ∂μ) = ∫⁻ t,a*movingPareto (Q t) ∂μ := by
    have he : Z =ᵐ[μ] (fun t => a*movingPareto (Q t)) := (ae_time T).mono fun t ht => hB t ht.1
    exact lintegral_congr_ae he
  change (∫⁻ t,Z t ∂μ) ≤ _
  rw [hL,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hS : (∫⁻ t,movingPareto (Q t) ∂μ) ≤ ENNReal.ofReal ((96/92:ℝ)*D) := by
    unfold movingPareto
    change (∫⁻ t,∫⁻ z,k z*Q t z ∂ν ∂μ) ≤ _
    have hm : Measurable (fun q : ℝ × ℝ => k q.2*Q q.1 q.2) :=
      (hk.comp measurable_snd).mul hQ
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have he (z : ℝ) : (∫⁻ t,k z*Q t z ∂μ) = k z*∫⁻ t,Q t z ∂μ := by
      have hZ : Measurable (fun t => Q t z) := hQ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hZ]
    simp_rw [he]
    refine (lintegral_mono_ae ?_).trans_eq (movingPareto_fourth hD)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    exact mul_le_mul_right (common_long_band_endpoint_time S hs hc hcc hT hTU hSmall hz.le hx) _
  refine (mul_le_mul_right hS _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/96:ℝ))]
  congr 1
  ring

end YauGap.Geometry
