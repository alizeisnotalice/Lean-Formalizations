module

public import Gap.Geometry.CommonCentralPrimitiveGradient
public import Gap.Geometry.CommonOmittedJet
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Moving.ActualScoreAngleBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped Topology ContDiff ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_gradient_time_integral (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ Q.U) (x : Amb n) :
    let m := activeSaturation s Q.raw
    let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
    IntervalIntegrable Z volume t Q.U ∧ gradS (Q.scale t) x = ∫ l in t..Q.U,Z l := by
  let U := Q.U
  let H := Q.raw
  let v := Q.scale
  let m := activeSaturation s H
  let G := fun l y => m l y/l^97
  let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
  let J := Icc t U
  have hJ := Q.cutoff_jets hs ht
  let K := fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1
  let j := fun l : ℝ => (x,l)
  have hK : ContinuousOn K (univ ×ˢ J) := hJ.2.2.1
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hKj : ContinuousOn (K ∘ j) J :=
    hK.comp hj.continuousOn (fun l hl => ⟨mem_univ x,hl⟩)
  let D := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hG : ContinuousOn (fun l => gradS (G l) x) J := by
    change ContinuousOn (D ∘ (K ∘ j)) J
    exact D.continuous.comp_continuousOn hKj
  have he (l : ℝ) (hl : l ∈ J) : Z l = (96*t^96) • gradS (G l) x := by
    have hsmooth := (Q.raw_jets hs.le ht).1 l hl
    have hm : ContDiff ℝ ∞ (m l) := by
      dsimp only [m,activeSaturation,movingRawWeight]
      exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hsmooth).div_const _))
    have hE : G l = (l^97)⁻¹ • m l := by
      funext y
      simp only [G,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    change movingHeatTimeDensity t l • gradS (m l) x = _
    rw [hE,congrFun (gradS_smul _ hm) x,Pi.smul_apply,smul_smul]
    rfl
  have hc : ContinuousOn Z J := (hG.const_smul (96*t^96)).congr (by intro l hl; exact he l hl)
  have hInt : IntervalIntegrable Z volume t U :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le htU])
  have h := actual_common_scale_gradient_formula Q hs ht htU x
  change gradS (v t) x = (96*t^96) • (∫ l in t..U, gradS (G l) x) at h
  change IntervalIntegrable Z volume t U ∧ gradS (v t) x = _
  refine ⟨hInt,h.trans ?_⟩
  rw [← intervalIntegral.integral_smul]
  symm
  apply intervalIntegral.integral_congr
  intro l hl
  apply he l
  change l ∈ Icc t (Q.U)
  rwa [← uIcc_of_le htU]


set_option maxHeartbeats 1250000 in
/-- The four original common primitive-gradient errors, with the actual
saturated tail and the same omitted high charge. -/
theorem common_primitive_gradient_error_split (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 < C₀) (htU : 2*t ≤ Q.U)
    (hCut : 4*cutoffTime t ≤ Q.U) (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hv : Q.scale t x ≤ C₀*s) :
    let τ := weighted ρ
    let L := cutoffTime t
    let F := commonOmittedWeight Q t
    let m := activeSaturation s Q.raw
    let R := commonHeatedCorrection Q
    scalePrimitiveGradient Q.scale t x-stressHeatPrimitiveGradient τ (Q.weight-F) t L x =
      (∫ l in Ioo 0 t,gradS (R l) x)+
      (∫ l in Ioc t L,((t/l)^96) • gradS (R l) x)+
      (∫ l in Ioc L Q.U,(timeKernel t l/l) • gradS (m l) x)+
      stressHeatPrimitiveGradient τ F t L x := by
  let τ := weighted ρ
  let v := Q.scale
  let U := Q.U
  let L := cutoffTime t
  let W := Q.weight
  let F := commonOmittedWeight Q t
  let H := Q.raw
  let m := activeSaturation s H
  let R₀ := Q.correction
  let R := commonHeatedCorrection Q
  let Wg := fun l => gradS (stressHeatApply τ W l) x
  let Rg := fun l => gradS (R l) x
  let Hg := fun l => gradS (H l) x
  let k := timeKernel t
  let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
  let J := Ioo 0 L
  let J₁ := Ioo 0 t
  let J₂ := Ioc t L
  let J₃ := Ioc L U
  change scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x =
      (∫ l in J₁, Rg l)+(∫ l in J₂, ((t/l)^96) • Rg l)+
      (∫ l in J₃, (k l/l) • gradS (m l) x)+stressHeatPrimitiveGradient τ F t L x
  have hLt : t ≤ L := (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
    (Real.rpow_one _)
  have hLp := ht.trans_le hLt
  have hL₂ : L ≤ 2*cutoffTime t := by dsimp only [L]; linarith only [hLp]
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hCut,hLp]
  have htU' : t ≤ U := hLt.trans hLU
  have hLin := actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall hx hv
  have hPrim := common_central_primitive_gradient_split Q hs ht hC
    (hLt.trans hL₂) htU hCut htSmall hSmall hx hv
  have hTime := common_gradient_time_integral Q hs ht htU' x
  have hZi : IntervalIntegrable Z volume t U := hTime.1
  have hEq : gradS (v t) x = ∫ l in t..U, Z l := hTime.2
  have hZ₁ (l : ℝ) (hl : l ∈ J₂) : (1/96:ℝ) • Z l = ((t/l)^96) • Hg l := by
    have hl₀ := ht.trans hl.1
    have hm := common_active_saturation_gradient Q hs hl₀
      (hl.2.trans hLU) hx (hLin l ⟨hl₀,hl.2.trans hL₂⟩).1
    change gradS (m l) x = l • Hg l at hm
    unfold Z
    rw [hm,smul_smul,smul_smul]
    congr 1
    unfold movingHeatTimeDensity
    rw [div_pow,show l^97=l^96*l by ring]
    field_simp [hl₀.ne']
  have hZ₂ (l : ℝ) (hl : l ∈ J₃) : (1/96:ℝ) • Z l = (k l/l) • gradS (m l) x := by
    have hl₀ := hLp.trans hl.1
    have hlT := hLt.trans hl.1.le
    unfold Z k
    rw [smul_smul,timeKernel_eq_power ht.le hl₀ hlT]
    congr 1
    unfold movingHeatTimeDensity
    rw [div_pow,show l^97=l^96*l by ring]
    field_simp [hl₀.ne']
  have hJ₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le htU').mp hZi
  have hJ₂ : IntegrableOn (fun l => ((t/l)^96) • Hg l) J₂ := by
    have h : IntegrableOn Z J₂ := hJ₀.mono_set (fun _ hl => ⟨hl.1,hl.2.trans hLU⟩)
    have hi : Integrable (fun l => (1/96:ℝ) • Z l) (volume.restrict J₂) :=
      Integrable.smul (1/96:ℝ) (show Integrable Z (volume.restrict J₂) from h)
    exact hi.congr ((ae_restrict_mem (μ := volume) (s := J₂) measurableSet_Ioc).mono hZ₁)
  have hV : (1/96:ℝ) • gradS (v t) x =
      (∫ l in J₂, ((t/l)^96) • Hg l)+(∫ l in J₃, (k l/l) • gradS (m l) x) := by
    have hI₁ : IntegrableOn Z J₂ := hJ₀.mono_set (fun _ hl => ⟨hl.1,hl.2.trans hLU⟩)
    have hI₂ : IntegrableOn Z J₃ := hJ₀.mono_set (fun _ hl => ⟨hLt.trans_lt hl.1,hl.2⟩)
    have hd : Disjoint J₂ J₃ := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.1.not_ge h₁.2)
    rw [hEq,intervalIntegral.integral_of_le htU',← Ioc_union_Ioc_eq_Ioc hLt hLU,
      setIntegral_union hd measurableSet_Ioc hI₁ hI₂,smul_add,← integral_smul,← integral_smul,
      setIntegral_congr_fun measurableSet_Ioc hZ₁,setIntegral_congr_fun measurableSet_Ioc hZ₂]
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hWi := commonWeight_integrable Q hs.le
  have hWb := Q.weight_bounded hs.le
  have hW₂ : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ hWb.1
  let M := commonWeightCap Q
  have hM : 0 ≤ M := Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le
    (pow_nonneg (Q.component i).M_nonneg 4)
  have hWJ : IntegrableOn (fun l => k l • Wg l) J :=
    stressHeatPrimitive_gradient_integrable hn p pair hWi hW₂ hM hW₀ hWb.2.2 ht hLp hx
  have hF' := common_omitted_jet Q hs ht htU
  have hF₂ : MemLp F 2 τ := hF'.1.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hFi : Integrable F τ := hF₂.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hF₀ : 0 ≤ᵐ[τ] F := ae_of_all _ fun y => (hF'.2.1 y).1
  have hF₁ : ∀ᵐ y ∂τ, F y ≤ M := hWb.2.2.mono fun y hy => ((hF'.2.1 y).2).trans hy
  have hFJ := stressHeatPrimitive_gradient_integrable hn p pair hFi hF₂ hM hF₀ hF₁ ht hLp hx
  have hHR (l : ℝ) (hl : l ∈ Ioc 0 Q.U) : Hg l = Wg l+Rg l := by
    let H₁ := stressHeatApply τ W l
    let H₂ := stressHeatApply τ (R₀ l) l
    have hRi := (Q.correction_integral_bound hl).1
    have he : H l = H₁+H₂ := by
      funext y
      change Q.raw l y = _
      rw [Q.raw_eq_density hl,Q.density_eq_stressHeat hs.le hl]
      exact stressHeatApply_add hn hl.1 pair.2.2.1.2.1 hWi hRi
    have hd₁ := stressHeatApply_hasFDerivAt hn pair hl.1 hWi x
    have hd₂ := stressHeatApply_hasFDerivAt hn pair hl.1 hRi x
    change gradS (H l) x = gradS H₁ x+gradS H₂ x
    rw [he]
    unfold gradS gradient
    rw [(hd₁.add hd₂).fderiv,hd₁.fderiv,hd₂.fderiv,map_add,map_add]
  have hWi₁ : IntegrableOn Wg J₁ := by
    have hi : IntegrableOn (fun l => k l • Wg l) J₁ := hWJ.mono_set (fun _ h => ⟨h.1,h.2.trans_le hLt⟩)
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro l hl
    change k l • Wg l = Wg l
    rw [show k l = 1 from timeKernel_eq_one hl.1 hl.2.le,one_smul]
  have hWi₂ : IntegrableOn (fun l => ((t/l)^96) • Wg l) J₂ := by
    have hWJ' : IntegrableOn (fun l => k l • Wg l) (Ioc 0 L) := by
      rw [IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
      exact hWJ
    have hi : IntegrableOn (fun l => k l • Wg l) J₂ := hWJ'.mono_set (fun _ hl => ⟨ht.trans hl.1,hl.2⟩)
    refine hi.congr_fun ?_ measurableSet_Ioc
    intro l hl
    exact congrArg (· • Wg l) (timeKernel_eq_power ht.le (ht.trans hl.1) hl.1.le)
  have hRi₁ : IntegrableOn Rg J₁ := by
    apply (hPrim.1.sub hWi₁).congr_fun _ measurableSet_Ioo
    intro l hl
    change Hg l-Wg l = Rg l
    rw [hHR l ⟨hl.1,hl.2.le.trans htU'⟩,add_sub_cancel_left]
  have hRi₂ : IntegrableOn (fun l => ((t/l)^96) • Rg l) J₂ := by
    apply (hJ₂.sub hWi₂).congr_fun _ measurableSet_Ioc
    intro l hl
    change ((t/l)^96) • Hg l-((t/l)^96) • Wg l = ((t/l)^96) • Rg l
    rw [hHR l ⟨ht.trans hl.1,hl.2.trans hLU⟩,smul_add,add_sub_cancel_left]
  have hA : ∫ l in J₁, Hg l = (∫ l in J₁, Wg l)+(∫ l in J₁, Rg l) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun l hl => hHR l ⟨hl.1,hl.2.le.trans htU'⟩),integral_add hWi₁ hRi₁]
  have hB : ∫ l in J₂, ((t/l)^96) • Hg l = (∫ l in J₂, ((t/l)^96) • Wg l)+(∫ l in J₂, ((t/l)^96) • Rg l) := by
    have he (l : ℝ) (hl : l ∈ J₂) : ((t/l)^96) • Hg l =
        ((t/l)^96) • Wg l+((t/l)^96) • Rg l := by rw [hHR l ⟨ht.trans hl.1,hl.2.trans hLU⟩,smul_add]
    rw [setIntegral_congr_fun measurableSet_Ioc he,integral_add hWi₂ hRi₂]
  have hW : stressHeatPrimitiveGradient τ W t L x = (∫ l in J₁, Wg l)+(∫ l in J₂, ((t/l)^96) • Wg l) := by
    change (∫ l in J, k l • Wg l) = _
    have hd : Disjoint (Ioc 0 t) J₂ := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.1.not_ge h₁.2)
    have hI₁ : IntegrableOn (fun l => k l • Wg l) (Ioc 0 t) := by
      rw [IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
      apply hWJ.mono_set
      exact fun _ h => ⟨h.1,h.2.trans_le hLt⟩
    have hI₂ : IntegrableOn (fun l => k l • Wg l) J₂ := by
      apply hWi₂.congr_fun _ measurableSet_Ioc
      exact fun l hl => congrArg (· • Wg l) (timeKernel_eq_power ht.le (ht.trans hl.1) hl.1.le).symm
    rw [restrict_Ioo_eq_restrict_Ioc,← Ioc_union_Ioc_eq_Ioc ht.le hLt,
      setIntegral_union hd measurableSet_Ioc hI₁ hI₂,← restrict_Ioo_eq_restrict_Ioc]
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro l hl
      change k l • Wg l = Wg l
      rw [show k l = 1 from timeKernel_eq_one hl.1 hl.2.le,one_smul]
    · apply setIntegral_congr_fun measurableSet_Ioc
      exact fun l hl => congrArg (· • Wg l) (timeKernel_eq_power ht.le (ht.trans hl.1) hl.1.le)
  have hWF : stressHeatPrimitiveGradient τ (W-F) t L x =
      stressHeatPrimitiveGradient τ W t L x-stressHeatPrimitiveGradient τ F t L x := by
    unfold stressHeatPrimitiveGradient
    rw [← integral_sub hWJ hFJ]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro l hl
    let H₁ := stressHeatApply τ W l
    let H₂ := stressHeatApply τ F l
    have he : stressHeatApply τ (W-F) l = H₁-H₂ := by
      funext y
      unfold H₁ H₂ stressHeatApply
      simp_rw [Pi.sub_apply,mul_sub]
      rw [integral_sub (integrable_stressHeatApply hn hl.1 (x := y) pair.2.2.1.2.1 hWi)
        (integrable_stressHeatApply hn hl.1 (x := y) pair.2.2.1.2.1 hFi)]
    change k l • gradS (stressHeatApply τ (W-F) l) x =
      k l • gradS H₁ x-k l • gradS H₂ x
    rw [he]
    have hd₁ := stressHeatApply_hasFDerivAt hn pair hl.1 hWi x
    have hd₂ := stressHeatApply_hasFDerivAt hn pair hl.1 hFi x
    have hG : gradS (H₁-H₂) x = gradS H₁ x-gradS H₂ x := by
      unfold gradS gradient
      rw [(hd₁.sub hd₂).fderiv,hd₁.fderiv,hd₂.fderiv,map_sub,map_sub]
    rw [hG,smul_sub]
  rw [hPrim.2,hV,hA,hB,hWF,hW]
  abel

end YauGap.Geometry
