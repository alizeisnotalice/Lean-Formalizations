module

public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Moving.ActualBandJointMeasure
public import Gap.Moving.HeatErrorMoments
public import Gap.Geometry.CommonGaussianOccupation
public import Gap.Endpoint.CommonLawMassBudget

/-! # Short-time contribution to the genuine common-band primitive budget -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Transport YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 900000 in
theorem common_short_band_primitive (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C t : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t) (htU : 2*t ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ := S.law.restrict (centralBand c C s S.scale t)
    let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (S.scale t x))
    (∫⁻ l in Ioc 0 t, ENNReal.ofReal (timeKernel t l)*(∫⁻ y,positiveKernel n (l,x,y) ∂σ))
      ≤ ENNReal.ofReal ((24*C*Real.exp 1935000)*(100/49:ℝ)*s*
        Real.exp (-((max 0 (d-240000))^2/1000000000))) := by
  let σ := S.law.restrict (centralBand c C s S.scale t)
  let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (S.scale t x))
  let F l := timeKernel t l*(t/l)^(51/100:ℝ)
  let B := (24*C*Real.exp 1935000)*(s/t)
  let E := Real.exp (-((max 0 (d-240000))^2/1000000000))
  change (∫⁻ l in Ioc 0 t,ENNReal.ofReal (timeKernel t l)*(∫⁻ y,positiveKernel n (l,x,y) ∂σ))
    ≤ ENNReal.ofReal ((24*C*Real.exp 1935000)*(100/49:ℝ)*s*E)
  let : IsFiniteMeasure S.law := ⟨by exact (S.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hC := hc.trans_le hcc
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : Real.exp (-(d^2/245760000)) ≤ E := by
    apply Real.exp_le_exp.mpr
    change -(d^2/245760000) ≤ -((max 0 (d-240000))^2/1000000000)
    apply neg_le_neg
    have hd : 0 ≤ d := le_max_left _ _
    have hnum : (max 0 (d-240000))^2 ≤ d^2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le hd (sub_le_self _ (by norm_num))) _
    exact (div_le_div_of_nonneg_right hnum (by norm_num : (0:ℝ) ≤ 1000000000)).trans
      (div_le_div_of_nonneg_left (sq_nonneg d) (by norm_num) (by norm_num))
  have hF₀ : ∀ᵐ l ∂volume.restrict (Ioo (0:ℝ) t), 0 ≤ F l :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => by
      unfold F
      rw [timeKernel_eq_one hl.1 hl.2.le,one_mul]
      exact Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _
  have hM := timeKernel_short_moment (t := t) (a := 1) (p := 51/100) ht (by norm_num)
  have hEq (l : ℝ) (hl : l ∈ Ioo 0 t) :
      timeKernel t l*(t/l)^(51/100:ℝ)*l^(1:ℝ)/l = F l := by
    rw [Real.rpow_one,mul_div_cancel_right₀ _ hl.1.ne']
  have hMF : (∫⁻ l in Ioo 0 t, ENNReal.ofReal (F l)) = ENNReal.ofReal ((100/49:ℝ)*t) := by
    have hI := hM.1.congr_fun hEq measurableSet_Ioo
    rw [← ofReal_integral_eq_lintegral_ofReal hI hF₀,
      ← setIntegral_congr_fun measurableSet_Ioo hEq,hM.2,Real.rpow_one]
    congr 1
    ring
  have hPt : ∀ᵐ l ∂volume.restrict (Ioc 0 t),
      ENNReal.ofReal (timeKernel t l)*(∫⁻ y,positiveKernel n (l,x,y) ∂σ) ≤
        ENNReal.ofReal (B*E)*ENNReal.ofReal (F l) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    have hl' : l ∈ Ioc 0 t := hl
    have htime : 0 ≤ timeKernel t l := by rw [timeKernel_eq_one hl'.1 hl'.2]; norm_num
    rw [lintegral_positiveKernel_eq hn hσ hl'.1 hx,← ENNReal.ofReal_mul htime,
      ← ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have h := S.restricted_band_heat hs hc hcc ht htU hSmall hl' hx
    change measureHeat σ l x ≤ B*(t/l)^(51/100:ℝ)*Real.exp (-(d^2/245760000)) at h
    calc
      _ ≤ timeKernel t l*(B*(t/l)^(51/100:ℝ)*Real.exp (-(d^2/245760000))) :=
        mul_le_mul_of_nonneg_left h htime
      _ ≤ timeKernel t l*(B*(t/l)^(51/100:ℝ)*E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
          (mul_nonneg hB (Real.rpow_nonneg (div_nonneg ht.le hl'.1.le) _))) htime
      _ = _ := by unfold F; ring
  refine (lintegral_mono_ae hPt).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← restrict_Ioo_eq_restrict_Ioc,hMF,
    ← ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_nonneg _))]
  congr 1
  unfold B
  field_simp [ht.ne']
  <;> ring

end YauGap.Geometry
