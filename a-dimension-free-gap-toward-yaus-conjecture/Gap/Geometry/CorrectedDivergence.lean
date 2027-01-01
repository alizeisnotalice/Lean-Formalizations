module

public import Gap.Geometry.MixedBochner

/-! # Distributional divergence of the actual corrected Hessian -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem stressDivTest_product {g : Amb n → ℝ} {Y : Amb n → Amb n} {x : Amb n}
    (hg : ContDiff ℝ ∞ g) (hY : ContDiff ℝ ∞ Y) (hA : Admissible x (A x)) :
    stressDivTest A (fun z => g z • Y z) x =
      g x * stressDivTest A Y x + ⟪A x (gradient g x), Y x⟫_ℝ := by
  have hRank :
      ((A x).comp ((fderiv ℝ g x).smulRight (Y x))).toLinearMap =
        (fderiv ℝ g x).toLinearMap.smulRight (A x (Y x)) := by
    ext y
    simp
  unfold stressDivTest
  rw [fderiv_fun_smul (hg.differentiable (by simp) x) (hY.differentiable (by simp) x),
    ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add,
    hRank, LinearMap.trace_smulRight, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  change _ + fderiv ℝ g x (A x (Y x)) = _
  rw [← inner_gradient_left, ← hA.2.1]

private theorem continuous_stressDivTest (hA : Continuous A) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) : Continuous (stressDivTest A Y) := by
  change Continuous (fun x => LinearMap.trace ℝ (Amb n) ((A x).comp (fderiv ℝ Y x)).toLinearMap)
  simp_rw [← Hodge.traceCLM_apply]
  exact (Hodge.traceCLM n).continuous.comp (hA.clm_comp (hY.continuous_fderiv (by simp)))

private theorem weighted_stationarity_product (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} {Y : Amb n → Amb n}
    (hg : ContDiff ℝ ∞ g) (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, (ρ x * g x) * stressDivTest A Y x ∂round n) =
      -(∫ x, ρ x * ⟪A x (gradient g x), Y x⟫_ℝ ∂round n) := by
  have hst := h.2.2.1.2.2.2.2 (fun x => g x • Y x) (hg.smul hY)
    (fun x hx => by rw [real_inner_smul_left, hTan x hx, mul_zero])
  rw [weighted_integral_eq_mul h] at hst
  have hEq : (fun x => ρ x * stressDivTest A (fun z => g z • Y z) x) =ᵐ[round n]
      fun x => (ρ x * g x) * stressDivTest A Y x + ρ x * ⟪A x (gradient g x), Y x⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    rw [stressDivTest_product hg hY (h.2.2.2 x hx).2.1]
    ring
  have hR := isotropic_round_stress hn
  have h1 := (h.1.continuous.mul hg.continuous).mul (continuous_stressDivTest h.2.1.continuous hY)
  have h2 := h.1.continuous.mul ((h.2.1.continuous.clm_apply (contDiff_gradient hg).continuous).inner hY.continuous)
  have hi : Integrable (fun x => (ρ x * g x) * stressDivTest A Y x) (round n) := hR.integrable h1
  have hj : Integrable (fun x => ρ x * ⟪A x (gradient g x), Y x⟫_ℝ) (round n) := hR.integrable h2
  rw [integral_congr_ae hEq, integral_add hi hj] at hst
  exact eq_neg_of_add_eq_zero_left hst

private theorem pairing_covD_proj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (Y : Amb n → Amb n) :
    ⟪tensorCoordinates (covD Y x), tensorCoordinates (proj x)⟫_ℝ = divS Y x := by
  rw [tensor_inner_eq_trace _ _ (proj_inner_swap x)]
  have hP : (proj x).comp (proj x) = proj x := ContinuousLinearMap.ext (proj_idempotent hn hx)
  simp only [covD, divS, ← ContinuousLinearMap.comp_assoc _ (proj x), hP]

/-- The actual weak divergence is (s,df-
ho A,dg) at a corrected charge. -/
theorem corrected_divergence_weak (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, ⟪tensorCoordinates (correctedTensor ρ A s f g x),
      tensorCoordinates (covD Y x)⟫_ℝ ∂round n) =
      -(∫ x, ⟪s • gradS f x - ρ x • A x (gradS g x), Y x⟫_ℝ ∂round n) := by
  let r := round n
  let H := fun x => tensorCoordinates (hessS f x)
  let D := fun x => tensorCoordinates (covD Y x)
  have hR := isotropic_round_stress hn
  have hEq :
      (fun x => ⟪tensorCoordinates (correctedTensor ρ A s f g x), D x⟫_ℝ) =ᵐ[r]
      fun x => s * (⟪H x, D x⟫_ℝ - lapS f x * divS Y x) -
        (ρ x * g x) * stressDivTest A Y x := by
    filter_upwards [round_support n] with x hx
    have hA := (h.2.2.2 x hx).2.1
    change ⟪tensorCoordinates (correctedTensor ρ A s f g x), tensorCoordinates (covD Y x)⟫_ℝ = _
    rw [correctedTensor, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, complement, map_sub, inner_sub_left,
      real_inner_comm (tensorCoordinates (covD Y x)) (tensorCoordinates (proj x)),
      real_inner_comm (tensorCoordinates (covD Y x)) (tensorCoordinates (A x))]
    rw [pairing_covD_proj hn hx, tensor_inner_eq_trace _ _ hA.2.1, trace_covD_stress hA]
    change s * ⟪H x, D x⟫_ℝ + (ρ x * g x) * (divS Y x - stressDivTest A Y x) = _
    have he := hg x hx
    nlinarith only [congrArg (fun t => t * divS Y x) he]
  have hT : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hH : Continuous H := hT.comp (contDiff_covD (contDiff_gradS hf)).continuous
  have hD : Continuous D := hT.comp (contDiff_covD hY).continuous
  have hI : Integrable (fun x => ⟪H x, D x⟫_ℝ) r := hR.integrable (hH.inner hD)
  have hJ : Integrable (fun x => lapS f x * divS Y x) r :=
    hR.integrable ((contDiff_lapS hf).continuous.mul (contDiff_divS hY).continuous)
  have hIJ : Integrable (fun x => s * (⟪H x, D x⟫_ℝ - lapS f x * divS Y x)) r :=
    (hI.sub hJ).const_mul s
  have hK : Integrable (fun x => (ρ x * g x) * stressDivTest A Y x) r :=
    hR.integrable ((h.1.continuous.mul hgSmooth.continuous).mul
      (continuous_stressDivTest h.2.1.continuous hY))
  have hWeak := round_mixed_bochner hn hf hY hTan
  change (∫ x, ⟪H x, D x⟫_ℝ ∂r) + (∫ x, ⟪gradS f x, Y x⟫_ℝ ∂r) =
    ∫ x, lapS f x * divS Y x ∂r at hWeak
  change (∫ x, ⟪tensorCoordinates (correctedTensor ρ A s f g x), D x⟫_ℝ ∂r) = _
  rw [integral_congr_ae hEq, integral_sub hIJ hK, integral_const_mul, integral_sub hI hJ,
    ← hWeak, weighted_stationarity_product hn h hgSmooth hY hTan]
  have hRhs : (fun x => ⟪s • gradS f x - ρ x • A x (gradS g x), Y x⟫_ℝ) =ᵐ[r]
      fun x => s * ⟪gradS f x, Y x⟫_ℝ - ρ x * ⟪A x (gradient g x), Y x⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    have hA := (h.2.2.2 x hx).2.1
    have he : A x (gradS g x) = A x (gradient g x) :=
      DFunLike.congr_fun (comp_proj_of_annihilates hA.1) _
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, he]
  have hV : Integrable (fun x => s * ⟪gradS f x, Y x⟫_ℝ) r :=
    (hR.integrable ((contDiff_gradS hf).continuous.inner hY.continuous)).const_mul s
  have hG : Integrable (fun x => ρ x * ⟪A x (gradient g x), Y x⟫_ℝ) r :=
    hR.integrable (h.1.continuous.mul ((h.2.1.continuous.clm_apply
      (contDiff_gradient hgSmooth).continuous).inner hY.continuous))
  rw [integral_congr_ae hRhs, integral_sub hV hG, integral_const_mul]
  ring

end YauGap.Geometry
