module

public import Gap.Angular.PointwiseProjectedScore

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff TensorProduct

@[expose] public section

namespace YauGap.Heat

open YauGap.Geometry

variable {n : ℕ} {t : ℝ} {x : Amb n}

noncomputable def angularError (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (F : Amb n → ℝ) (e : Amb n ⊗[ℝ] Amb n) (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y * F y^2 * projectedLineGap n A e y ∂τ

/-- The projected normal-score estimate with the same fixed bivector line
in the angular error and in the projection. -/
theorem projected_normalScore (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    {F : Amb n → ℝ} (hF : Continuous F) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    ‖lineComplement e (normalScoreVector n (weighted ρ) A F t x)‖ ^ 2 ≤
      angularError n (weighted ρ) A F e t x *
        (deriv (heatMass n (weighted ρ) x) t + heatMass n (weighted ρ) x t / (2*t)) := by
  let τ := weighted ρ
  have hs : IsStress τ A := h.2.2.1
  let K := kernel n t x
  have hK := kernel_slice hn ht x
  let B := complement A
  let G := gradS K
  have hG : Continuous G := (contDiff_gradS hK).continuous
  let C := lineComplement e
  let V (y : Amb n) := F y • sphereBivector n y (B y (G y))
  let W (y : Amb n) := K y * F y^2 * projectedLineGap n A e y
  let E := normalScoreEnergy n A x t
  let f (y : Amb n) := Real.sqrt (W y)
  let g (y : Amb n) := Real.sqrt (E y)
  have hV : Integrable V τ :=
    hs.integrable (hF.smul (sphereBivector_continuous continuous_id
      ((continuous_complement h.2.1.continuous).clm_apply hG)))
  have hC : Integrable (fun y ↦ C (V y)) τ := C.integrable_comp hV
  have hW : Continuous W := (hK.continuous.mul (hF.pow 2)).mul
    (continuous_projectedLineGap h.2.1.continuous e)
  have hEm : Measurable E :=
    (((continuous_complement h.2.1.continuous).clm_apply hG).inner hG).measurable.div
      hK.continuous.measurable
  have hW0 : ∀ᵐ y ∂τ, 0 ≤ W y := by
    filter_upwards [hs.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ht hx hy).le (sq_nonneg _))
      (projectedLineGap_and_normal_CS hn h hy he (G y)).1
  have hE0 : ∀ᵐ y ∂τ, 0 ≤ E y := by
    filter_upwards [hs.2.1,hs.2.2.2.1] with y hy hyA
    exact div_nonneg (complement_pos hn hy hyA _) (kernel_positive hn ht hx hy).le
  have hf2 : (fun y ↦ f y^2) =ᵐ[τ] W := hW0.mono (fun _ hy ↦ Real.sq_sqrt hy)
  have hg2 : (fun y ↦ g y^2) =ᵐ[τ] E := hE0.mono (fun _ hy ↦ Real.sq_sqrt hy)
  have hf : MemLp f 2 τ :=
    (memLp_two_iff_integrable_sq hW.sqrt.aestronglyMeasurable).2 ((hs.integrable hW).congr hf2.symm)
  have hg : MemLp g 2 τ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp hEm).aestronglyMeasurable).2
      ((normalScoreEnergy_integrable hn h ht hx).congr hg2.symm)
  have hfg : Integrable (fun y ↦ f y * g y) τ := memLp_one_iff_integrable.mp (hf.mul hg)
  have hp : ∀ᵐ y ∂τ, ‖C (V y)‖ ≤ f y * g y := by
    filter_upwards [hs.2.1, hf2, hg2] with y hy hfy hgy
    have hk0 : 0 < K y := kernel_positive hn ht hx hy
    have hCS := (projectedLineGap_and_normal_CS hn h hy he (G y)).2.2
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,hfy,hgy]
    change ‖C (F y • sphereBivector n y (B y (G y)))‖ ^ 2 ≤ W y * E y
    rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have heq : W y * E y = F y^2 * (projectedLineGap n A e y * ⟪B y (G y), G y⟫) := by
      change (K y * F y^2 * projectedLineGap n A e y) * (⟪B y (G y), G y⟫ / K y) = _
      field_simp [hk0.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
  have hNorm := (norm_integral_le_integral_norm (μ := τ) (fun y ↦ C (V y))).trans
    (integral_mono_ae hC.norm hfg hp)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hf hg
  have hf0 (y : Amb n) : 0 ≤ f y := Real.sqrt_nonneg _
  have hg0 (y : Amb n) : 0 ≤ g y := Real.sqrt_nonneg _
  simp only [abs_of_nonneg (hf0 _), abs_of_nonneg (hg0 _)] at hCS
  have hProduct := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans hCS) 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)), integral_congr_ae hf2,
    integral_congr_ae hg2] at hProduct
  have hWInt : 0 ≤ ∫ y, W y ∂τ := integral_nonneg_of_ae hW0
  change ‖C (normalScoreVector n τ A F t x)‖^2 ≤ _
  rw [normalScoreVector,map_neg,norm_neg,← C.integral_comp_comm hV]
  exact hProduct.trans (mul_le_mul_of_nonneg_left (normalScoreEnergy_integral_le hn h ht hx) hWInt)

end YauGap.Heat
