module

public import Gap.Moving.CentralPrimitiveGradientSplit
public import Gap.Moving.ActualGradientTimeIntegral
public import Gap.Moving.SharpOmittedSource
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Moving.EarlyAuxiliaryGradient

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

set_option maxHeartbeats 1200000 in
/-- Exact error split for the original dV and the sharp truncated
primitive of the complementary obstacle weight. -/
theorem actual_primitive_gradient_error_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ
      ∂weighted ρ) ≤ 9*K)
    {t C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 < C₀) (htU : 2*t ≤ ε^2/32)
    (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let L := cutoffTime t
    let W := obstacleWeight b (weightedH2Value p u)
    let F := sharpHighObstacleWeight s t b p u (v t)
    let H := actualMovingDensity hn p pair hε b u q
    let m := activeSaturation s H
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let R := fun l => stressHeatApply τ (auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p (G l)) l
    v t x ≤ C₀*s →
      scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x =
        (∫ l in Ioo 0 t, gradS (R l) x)+
        (∫ l in Ioc t L, ((t/l)^96) • gradS (R l) x)+
        (∫ l in Ioc L U, (timeKernel t l/l) • gradS (m l) x)+
        stressHeatPrimitiveGradient τ F t L x := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let U := ε^2/32
  let L := cutoffTime t
  let W := obstacleWeight b (weightedH2Value p u)
  let F := sharpHighObstacleWeight s t b p u (v t)
  let H := actualMovingDensity hn p pair hε b u q
  let m := activeSaturation s H
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) f
  let R₀ := fun l => auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p (G l)
  let R := fun l => stressHeatApply τ (R₀ l) l
  let Wg := fun l => gradS (stressHeatApply τ W l) x
  let Rg := fun l => gradS (R l) x
  let Hg := fun l => gradS (H l) x
  let k := timeKernel t
  let Z := fun l => movingHeatTimeDensity t l • gradS (m l) x
  let J := Ioo 0 L
  let J₁ := Ioo 0 t
  let J₂ := Ioc t L
  let J₃ := Ioc L U
  change v t x ≤ C₀*s →
    scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x =
      (∫ l in J₁, Rg l)+(∫ l in J₂, ((t/l)^96) • Rg l)+
      (∫ l in J₃, (k l/l) • gradS (m l) x)+stressHeatPrimitiveGradient τ F t L x
  intro hv
  have hLt : t ≤ L := (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
    (Real.rpow_one _)
  have hLp := ht.trans_le hLt
  have hL₂ : L ≤ 2*cutoffTime t := by dsimp only [L]; linarith only [hLp]
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hCut,hLp]
  have htU' : t ≤ U := hLt.trans hLU
  have hθt : 0 < ε^2-2*L := by
    unfold U at hLU
    linarith only [pow_pos hε 2,hLU]
  have hLin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu ht hC htU hCut htSmall hSmall hx hv
  have hPrim := actual_central_primitive_gradient_split hn p pair hs hε hb hM u q hq hq₀ hu ht hC
    (hLt.trans hL₂) htU hCut htSmall hSmall hx hv
  have hTime := actual_gradient_time_integral hn p pair (b := b) hs hε hM u q hq hu ht htU' x
  have hZi : IntervalIntegrable Z volume t U := hTime.1
  have hEq : gradS (v t) x = ∫ l in t..U, Z l := hTime.2
  have hZ₁ (l : ℝ) (hl : l ∈ J₂) : (1/96:ℝ) • Z l = ((t/l)^96) • Hg l := by
    have hl₀ := ht.trans hl.1
    have hm := actual_active_saturation_gradient hn p pair hs hε hb hM u q hq hq₀ hu hl₀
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
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hW₂ := obstacleWeight_memLp p pair u b M huM
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ fun y => obstacleWeight_nonneg _ _ y
  have hW₁ : ∀ᵐ y ∂τ, W y ≤ M^4 := by
    filter_upwards [huM] with y hy
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hb,hy]) hM) _
  have hWJ : IntegrableOn (fun l => k l • Wg l) J :=
    stressHeatPrimitive_gradient_integrable hn p pair hWi hW₂ (pow_nonneg hM 4) hW₀ hW₁ ht hLp hx
  have hF' := actual_sharp_high_obstacle_source hn p pair hs hε hb hM u q hq hq₀ hu hqK hE ht htU hD
  have hFi : Integrable F τ := hF'.2.2.1
  have hF₂ : MemLp F 2 τ := hF'.2.1
  have hF₀ : 0 ≤ᵐ[τ] F := ae_of_all _ hF'.1
  have hF₁ : ∀ᵐ y ∂τ, F y ≤ M^4 := by
    filter_upwards [hW₁] with y hy
    exact (mul_le_of_le_one_left (obstacleWeight_nonneg _ _ _)
      (sharpHighScalarCutoff_mem_Icc (s/t^18) (v t y)).2).trans hy
  have hFJ := stressHeatPrimitive_gradient_integrable hn p pair hFi hF₂ (pow_nonneg hM 4) hF₀ hF₁ ht hLp hx
  have hR₀i (l : ℝ) : Integrable (R₀ l) τ := by
    have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
      filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
      exact he.trans_le hy
    exact (obstacleWeight_integrable p pair (G l) 0 M
      (intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM)).const_mul _
  have hHR (l : ℝ) (hl : 0 < l) : Hg l = Wg l+Rg l := by
    let H₁ := stressHeatApply τ W l
    let H₂ := stressHeatApply τ (R₀ l) l
    have he : H l = H₁+H₂ := by
      funext y
      exact stressHeatApply_add hn hl pair.2.2.1.2.1 hWi (hR₀i l)
    have hd₁ := stressHeatApply_hasFDerivAt hn pair hl hWi x
    have hd₂ := stressHeatApply_hasFDerivAt hn pair hl (hR₀i l) x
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
    rw [hHR l hl.1,add_sub_cancel_left]
  have hRi₂ : IntegrableOn (fun l => ((t/l)^96) • Rg l) J₂ := by
    apply (hJ₂.sub hWi₂).congr_fun _ measurableSet_Ioc
    intro l hl
    change ((t/l)^96) • Hg l-((t/l)^96) • Wg l = ((t/l)^96) • Rg l
    rw [hHR l (ht.trans hl.1),smul_add,add_sub_cancel_left]
  have hA : ∫ l in J₁, Hg l = (∫ l in J₁, Wg l)+(∫ l in J₁, Rg l) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun l hl => hHR l hl.1),integral_add hWi₁ hRi₁]
  have hB : ∫ l in J₂, ((t/l)^96) • Hg l = (∫ l in J₂, ((t/l)^96) • Wg l)+(∫ l in J₂, ((t/l)^96) • Rg l) := by
    have he (l : ℝ) (hl : l ∈ J₂) : ((t/l)^96) • Hg l =
        ((t/l)^96) • Wg l+((t/l)^96) • Rg l := by rw [hHR l (ht.trans hl.1),smul_add]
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

end YauGap.Moving
