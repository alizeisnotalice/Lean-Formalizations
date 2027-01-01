module

public import Gap.Angular.ActualProjectedScore
public import Gap.Moving.HeatNormalScore
public import Gap.Recovery.TraceDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Metric Geometry Selection Heat Moving
open scoped InnerProductSpace ContDiff TensorProduct

variable {n : ℕ}

def annulusAngleDensity (τ : Measure (Amb n)) (A : Amb n → End n)
    (V : Amb n → ℝ) (η : Amb n ⊗[ℝ] Amb n) (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y * V y * projectedLineGap n A η y ∂τ

/-- Pointwise projected score for the true annulus source. The reference
weight V occurs in the angular end and e² in the normal score. -/
theorem annulus_projected_score (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {V e p : Amb n → ℝ} (hV : Continuous V) (he : Continuous e) (hp : Continuous p)
    {η : Amb n ⊗[ℝ] Amb n} (hη : ‖η‖ = 1) {C : ℝ}
    (hVpos : ∀ᵐ y ∂weighted ρ, 0 ≤ V y)
    (hpBound : ∀ᵐ y ∂weighted ρ, p y ^ 2 ≤ C^2 * e y ^ 2 * V y) :
    ‖lineComplement η (normalScoreVector n (weighted ρ) A p t x)‖ ^ 2 ≤
      C ^ 2 * annulusAngleDensity (weighted ρ) A V η t x *
        ∫ y, normalScoreEnergy n A x t y * e y ^ 2 ∂weighted ρ := by
  let τ := weighted ρ
  have hs : IsStress τ A := h.2.2.1
  let : IsProbabilityMeasure τ := hs.1
  let K := kernel n t x
  have hK := kernel_slice hn ht x
  let G := gradS K
  have hG : Continuous G := (contDiff_gradS hK).continuous
  let W : Amb n → Amb n ⊗[ℝ] Amb n := fun y =>
    p y • sphereBivector n y (complement A y (G y))
  let E := normalScoreEnergy n A x t
  let F := fun y => C ^ 2 * (K y * V y * projectedLineGap n A η y)
  let D := fun y => E y * e y ^ 2
  have hF : Continuous F := (((hK.continuous.mul hV).mul
    (continuous_projectedLineGap h.2.1.continuous η)).const_mul _)
  have hFs : ∀ᵐ y ∂τ, 0 ≤ F y := by
    filter_upwards [hs.2.1, hVpos] with y hy hVy
    exact mul_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (kernel_positive hn ht hx hy).le hVy)
      ((projectedLineGap_and_normal_CS hn h hy hη (G y)).1))
  have hDs : ∀ᵐ y ∂τ, 0 ≤ D y := by
    filter_upwards [hs.2.1, hs.2.2.2.1] with y hy ha
    exact mul_nonneg (div_nonneg (complement_pos hn hy ha _) (kernel_positive hn ht hx hy).le) (sq_nonneg _)
  have hDM : Measurable D := by
    have hEm : Measurable E := (((continuous_complement h.2.1.continuous).clm_apply hG).inner
      hG).measurable.div hK.continuous.measurable
    exact hEm.mul (he.pow 2).measurable
  have hDI : Integrable D τ := by
    have hSupport : ∀ᵐ y ∂τ, y ∈ Metric.sphere (0 : Amb n) (Real.sqrt n) :=
      hs.2.1.mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy
    exact integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hSupport
      (he.pow 2).continuousOn (normalScoreEnergy_integrable hn h ht hx)
  have hWI : Integrable W τ := hs.integrable
    (hp.smul (sphereBivector_continuous continuous_id ((continuous_complement h.2.1.continuous).clm_apply hG)))
  have hPI : Integrable (fun y => lineComplement η (W y)) τ := (lineComplement η).integrable_comp hWI
  let f := fun y => Real.sqrt (F y)
  let g := fun y => Real.sqrt (D y)
  have hf2 : (fun y => f y ^ 2) =ᵐ[τ] F := hFs.mono fun _ hy => Real.sq_sqrt hy
  have hg2 : (fun y => g y ^ 2) =ᵐ[τ] D := hDs.mono fun _ hy => Real.sq_sqrt hy
  have hf : MemLp f 2 τ := (memLp_two_iff_integrable_sq hF.sqrt.aestronglyMeasurable).2
    ((hs.integrable hF).congr hf2.symm)
  have hg : MemLp g 2 τ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp hDM).aestronglyMeasurable).2 (hDI.congr hg2.symm)
  have hfg : Integrable (fun y => f y * g y) τ := memLp_one_iff_integrable.mp (hf.mul hg)
  have hPoint : ∀ᵐ y ∂τ, ‖lineComplement η (W y)‖ ≤ f y * g y := by
    filter_upwards [hs.2.1, hs.2.2.2.1, hpBound, hf2, hg2] with y hy hAy hpY hfY hgY
    have hk : 0 < K y := kernel_positive hn ht hx hy
    have hGap := projectedLineGap_and_normal_CS hn h hy hη (G y)
    have hNormal : 0 ≤ ⟪complement A y (G y), G y⟫_ℝ := complement_pos hn hy hAy _
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, hfY, hgY]
    change ‖lineComplement η (p y • sphereBivector n y (complement A y (G y)))‖ ^ 2 ≤ F y * D y
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ p y^2 * (projectedLineGap n A η y * ⟪complement A y (G y), G y⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hGap.2.2 (sq_nonneg _)
      _ ≤ (C^2 * e y^2 * V y) * (projectedLineGap n A η y * ⟪complement A y (G y), G y⟫_ℝ) :=
        mul_le_mul_of_nonneg_right hpY (mul_nonneg hGap.1 hNormal)
      _ = F y * D y := by
        change _ = (C ^ 2 * (K y * V y * projectedLineGap n A η y)) *
          ((⟪complement A y (G y), G y⟫_ℝ / K y) * e y^2)
        field_simp
  have hNorm := (norm_integral_le_integral_norm (μ := τ) (fun y => lineComplement η (W y))).trans
    (integral_mono_ae hPI.norm hfg hPoint)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hf hg
  have hf0 (y : Amb n) : 0 ≤ f y := Real.sqrt_nonneg _
  have hg0 (y : Amb n) : 0 ≤ g y := Real.sqrt_nonneg _
  simp only [abs_of_nonneg (hf0 _), abs_of_nonneg (hg0 _)] at hCS
  have hProd := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans hCS) 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), integral_congr_ae hf2, integral_congr_ae hg2] at hProd
  change ‖lineComplement η (normalScoreVector n τ A p t x)‖ ^ 2 ≤ _
  rw [normalScoreVector, map_neg, norm_neg, ← (lineComplement η).integral_comp_comm hWI]
  have heq : (∫ y, F y ∂τ) = C ^ 2 * annulusAngleDensity τ A V η t x := by
    simp only [F, K, annulusAngleDensity, integral_const_mul]
  rwa [heq] at hProd

end YauGap.Recovery
