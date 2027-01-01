module

public import Gap.Selection.PotentialPairing
public import Gap.Paper.Replacement
public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem firstVariation_weighted_integral {m f : Amb n → ℝ} (hm : Continuous m)
    (hpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ m x) :
    (∫ x, f x ∂weighted m) = ∫ x, m x * f x ∂round n := by
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hm.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [ENNReal.toReal_ofReal (hpos x hx),smul_eq_mul]

theorem weighted_positive_shell_ae {m : Amb n → ℝ} (hm : Continuous m) :
    ∀ᵐ x ∂weighted m, ‖x‖ = Real.sqrt n ∧ 0 < m x := by
  refine (ae_withDensity_iff hm.measurable.ennreal_ofReal).mpr ?_
  exact (round_support n).mono fun x hx h => ⟨hx, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)⟩

private theorem weighted_scale_stressDiv {T : Amb n → End n}
    {Y : Amb n → Amb n} (m : Amb n → ℝ) (x : Amb n) :
    stressDivTest (fun y => (m y)⁻¹ • T y) Y x = (m x)⁻¹*stressDivTest T Y x := by
  unfold stressDivTest
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.toLinearMap_smul,map_smul]
  rfl

/-- Turn an actual smooth volume-density tensor and its divergence into
Proposition 3.2 data. The denominator is used only on positive mass. -/
theorem cone_firstVariation (hn : 0 < n) {m G : Amb n → ℝ} {T : Amb n → End n}
    {H : Amb n → Amb n} (hm : Continuous m) (hG : Continuous G) (hT : Continuous T)
    (hH : Continuous H) (hpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ m x)
    (hCone : ∀ x, ‖x‖ = Real.sqrt n → Smoothing.Cone x (m x) (T x))
    (hZero : ∀ x, ‖x‖ = Real.sqrt n → m x = 0 → T x = 0 ∧ H x = 0)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪H x,x⟫_ℝ = 0)
    (hbound : ∀ x, ‖x‖ = Real.sqrt n → m x*‖(m x)⁻¹ • H x‖^2 ≤ G x)
    (hWeak : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      -(∫ x, stressDivTest T Y x ∂round n) = ∫ x, ⟪H x,Y x⟫_ℝ ∂round n) :
    HasFirstVariationStress (weighted m) (fun x => (m x)⁻¹ • T x) (fun x => (m x)⁻¹ • H x)
      ((∫ x, m x ∂round n) + ∫ x, G x ∂round n) := by
  let σ := weighted m
  let B := fun x => (m x)⁻¹ • T x
  let F := fun x => (m x)⁻¹ • H x
  letI : IsFiniteMeasure σ :=
    isFiniteMeasure_withDensity_ofReal ((Smoothing.round_param n).integrable hm).2
  have hPos := weighted_positive_shell_ae hm
  have hFs : AEStronglyMeasurable F σ :=
    ((hm.measurable.inv).smul hH.measurable).aestronglyMeasurable
  have hBs : AEStronglyMeasurable B σ :=
    ((hm.measurable.inv).smul hT.measurable).aestronglyMeasurable
  have hMeasure : Integrable (fun x => m x*‖F x‖^2) (round n) :=
    ((Smoothing.round_param n).integrable hG).mono'
      ((hm.measurable.mul (((hm.measurable.inv).smul hH.measurable).norm.pow_const 2)).aestronglyMeasurable)
      ((round_support n).mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (hpos x hx) (sq_nonneg _))]
        exact hbound x hx)
  have hF₂ : MemLp F 2 σ := by
    refine (memLp_two_iff_integrable_sq_norm hFs).mpr ?_
    unfold σ weighted
    rw [integrable_withDensity_iff_integrable_smul₀' hm.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hMeasure.congr ((round_support n).mono fun x hx => ?_)
    simp only [ENNReal.toReal_ofReal (hpos x hx),smul_eq_mul]
  refine ⟨inferInstance,hPos.mono (fun x hx => hx.1),hBs,
    hPos.mono (fun x hx => (hCone x hx.1).normalize hx.2),hF₂,?_,?_,?_⟩
  · filter_upwards [hPos] with x hx
    change ⟪(m x)⁻¹ • H x,x⟫_ℝ = 0
    rw [real_inner_smul_left,hTan x hx.1,mul_zero]
  · have hMass : σ.real univ = ∫ x, m x ∂round n := by
      simpa only [integral_const,Measure.real,smul_eq_mul,mul_one] using
        (firstVariation_weighted_integral (f := fun _ => (1:ℝ)) hm hpos)
    rw [hMass, firstVariation_weighted_integral hm hpos]
    apply add_le_add_right
    exact integral_mono_ae hMeasure ((Smoothing.round_param n).integrable hG)
      ((round_support n).mono hbound)
  · intro Y hY hYT
    change -(∫ x, stressDivTest B Y x ∂weighted m) = ∫ x, ⟪F x,Y x⟫_ℝ ∂weighted m
    rw [firstVariation_weighted_integral hm hpos, firstVariation_weighted_integral hm hpos]
    have hL : (fun x => m x * stressDivTest B Y x) =ᵐ[round n] stressDivTest T Y := by
      filter_upwards [round_support n] with x hx
      rw [weighted_scale_stressDiv]
      by_cases hz : m x = 0
      · simp [hz,stressDivTest,(hZero x hx hz).1]
      · rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
    have hR : (fun x => m x*⟪F x,Y x⟫_ℝ) =ᵐ[round n] fun x => ⟪H x,Y x⟫_ℝ := by
      filter_upwards [round_support n] with x hx
      change m x * ⟪(m x)⁻¹ • H x,Y x⟫_ℝ = _
      rw [real_inner_smul_left]
      by_cases hz : m x = 0
      · simp [hz,(hZero x hx hz).2]
      · rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
    rw [integral_congr_ae hL,integral_congr_ae hR]
    exact hWeak Y hY hYT

end YauGap.Selection
