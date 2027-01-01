module

public import Gap.Geometry.RoundBochner
public import Gap.Geometry.CorrectedAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The corrected Hessian trace and squared-norm identities -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}

def stressCovariance (τ : Measure (Amb n)) (f g : Amb n → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂τ) * (g x - ∫ y, g y ∂τ) ∂τ

def correctedTensor (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (f g : Amb n → ℝ) (x : Amb n) : End n :=
  s • hessS f x + (ρ x * g x) • complement A x

def normalDefect (ρ : Amb n → ℝ) (A : Amb n → End n) (g : Amb n → ℝ) : ℝ :=
  ∫ x, (ρ x * g x) ^ 2 * (1 - hsSq (complement A x)) ∂round n

theorem normalDefect_nonneg (hn : 0 < n) (h : SmoothPair ρ A) (g : Amb n → ℝ) :
    0 ≤ normalDefect ρ A g := by
  apply integral_nonneg_of_ae
  filter_upwards [round_support n] with x hx
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1))

theorem correctedTensor_trace (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {s : ℝ} {f g : Amb n → ℝ}
    (hg : ρ x * g x = -s * lapS f x) :
    LinearMap.trace ℝ (Amb n) (correctedTensor ρ A s f g x).toLinearMap = 0 := by
  rw [correctedTensor, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, map_smul,
    trace_complement hn hx (h.2.2.2 x hx).2.1]
  change s * lapS f x + (ρ x * g x) * 1 = 0
  rw [hg]
  ring

theorem weighted_integral_eq_mul (h : SmoothPair ρ A) (F : Amb n → ℝ) :
    (∫ x, F x ∂weighted ρ) = ∫ x, ρ x * F x ∂round n := by
  have hm : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    (ENNReal.measurable_ofReal).comp h.1.continuous.measurable
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [ENNReal.toReal_ofReal (h.2.2.2 x hx).1.le, smul_eq_mul]

theorem chargeMean_zero (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    (∫ x, g x ∂weighted ρ) = 0 := by
  rw [weighted_integral_eq_mul h, integral_congr_ae ((round_support n).mono fun x hx => hg x hx),
    integral_const_mul, integral_round_lapS_zero hn hf, mul_zero]

theorem chargeCovariance_eq_gradient (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    stressCovariance (weighted ρ) f g = s * ∫ x, ‖gradS f x‖ ^ 2 ∂round n := by
  have hmean := chargeMean_zero hn h hf hg
  let μ := weighted ρ
  let m := ∫ x, f x ∂μ
  have hi : Integrable (fun x => f x * g x) μ :=
    h.2.2.1.integrable (hf.continuous.mul hgSmooth.continuous)
  have hj := (h.2.2.1.integrable hgSmooth.continuous).const_mul m
  rw [stressCovariance, hmean]
  change (∫ x, (f x - m) * (g x - 0) ∂μ) = _
  simp only [sub_zero, sub_mul]
  rw [integral_sub hi hj, integral_const_mul, hmean, mul_zero, sub_zero,
    weighted_integral_eq_mul h]
  have heq : (fun x => ρ x * (f x * g x)) =ᵐ[round n]
      fun x => (-s) * (f x * lapS f x) := by
    filter_upwards [round_support n] with x hx
    rw [mul_left_comm (ρ x), hg x hx]
    ring
  rw [integral_congr_ae heq, integral_const_mul]
  have he := round_green hn hf hf
  simp only [real_inner_self_eq_norm_sq] at he
  rw [he]
  ring

theorem chargeMixed_eq_trace (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    mixedEnergy (weighted ρ) A f g =
      s * ∫ x, lapS f x * ⟪tensorCoordinates (hessS f x), tensorCoordinates (A x)⟫_ℝ ∂round n := by
  rw [mixedEnergy_eq_integral_Lop hn h hf hgSmooth, weighted_integral_eq_mul h,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [← mul_assoc, hg x hx, tensor_inner_eq_trace _ _ (h.2.2.2 x hx).2.1.2.1, Lop]
  ring

private theorem hessS_trace_proj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (f : Amb n → ℝ) :
    ⟪tensorCoordinates (hessS f x), tensorCoordinates (proj x)⟫_ℝ = lapS f x := by
  rw [tensor_inner_eq_trace _ _ (proj_inner_swap x)]
  have hp : (proj x).comp (hessS f x) = hessS f x := by
    ext1 z
    exact proj_idempotent hn hx _
  rw [hp]
  rfl

private theorem continuous_hessS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (hessS f) := by
  unfold hessS covD
  exact continuous_proj.clm_comp
    (((contDiff_gradS hf).continuous_fderiv (by simp)).clm_comp continuous_proj)

private theorem continuous_lapS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (lapS f) := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  conv in lapS f => change fun x => LinearMap.trace ℝ (Amb n) (hessS f x).toLinearMap
  simp_rw [trace_in_orthonormal_basis b]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.inner ((continuous_hessS hf).clm_apply continuous_const)

/-- The integrated corrected Hessian square with nonnegative normal defect. -/
theorem corrected_square (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    (∫ x, hsSq (correctedTensor ρ A s f g x) ∂round n) + normalDefect ρ A g =
      2 * s * (mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2) := by
  have hRound := isotropic_round_stress hn
  let H := fun x => tensorCoordinates (hessS f x)
  let I := fun x : Amb n => tensorCoordinates (proj x)
  let T := fun x => tensorCoordinates (A x)
  let d := lapS f
  have hC : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hH : Continuous H := hC.comp (continuous_hessS hf)
  have hI : Continuous I := hC.comp continuous_proj
  have hT : Continuous T := hC.comp h.2.1.continuous
  have hd : Continuous d := continuous_lapS hf
  have hBochnerIntegrable := hRound.integrable ((hH.norm.pow 2).sub (hd.pow 2))
  have hMixedIntegrable := hRound.integrable (hd.mul (hH.inner hT) :
    Continuous (fun x => d x * ⟪H x, T x⟫_ℝ))
  have hBochner : (∫ x, ‖H x‖ ^ 2 - d x ^ 2 ∂round n) =
      -stressCovariance (weighted ρ) f g / s := by
    have h1 : Integrable (fun x => ‖H x‖ ^ 2) (round n) := hRound.integrable (hH.norm.pow 2)
    have h2 : Integrable (fun x => d x ^ 2) (round n) := hRound.integrable (hd.pow 2)
    rw [integral_sub h1 h2, chargeCovariance_eq_gradient hn h hf hgSmooth hg]
    have he := round_bochner hn hf
    change (∫ x, ‖H x‖ ^ 2 ∂round n) + (∫ x, ‖gradS f x‖ ^ 2 ∂round n) =
      ∫ x, d x ^ 2 ∂round n at he
    rw [← he]
    field_simp
    ring
  have hMixed : s * (∫ x, d x * ⟪H x, T x⟫_ℝ ∂round n) = mixedEnergy (weighted ρ) A f g :=
    (chargeMixed_eq_trace hn h hf hgSmooth hg).symm
  have hr := corrected_integral_of_bochner (round n) s (mixedEnergy (weighted ρ) A f g)
    (stressCovariance (weighted ρ) f g) H I T d
    ((round_support n).mono fun x hx => hessS_trace_proj hn hx f) hBochnerIntegrable
    hMixedIntegrable hBochner hMixed hs.ne'
  have hCt : Continuous (fun x => tensorCoordinates (correctedTensor ρ A s f g x)) := by
    simp only [correctedTensor, map_add, map_smul, complement, map_sub]
    exact (hH.const_smul s).add ((h.1.continuous.mul hgSmooth.continuous).smul (hI.sub hT))
  have hDN : Continuous (fun x => (ρ x * g x) ^ 2 * (1 - hsSq (complement A x))) := by
    simp only [hsSq, complement, map_sub]
    exact ((h.1.continuous.mul hgSmooth.continuous).pow 2).mul
      (continuous_const.sub ((hI.sub hT).norm.pow 2))
  have hZ : Integrable (fun x => hsSq (correctedTensor ρ A s f g x)) (round n) :=
    hRound.integrable (hCt.norm.pow 2)
  rw [normalDefect, ← integral_add hZ (hRound.integrable hDN)]
  refine (integral_congr_ae ?_).trans hr
  filter_upwards [round_support n] with x hx
  simp only [hsSq, correctedTensor, map_add, map_smul, complement, map_sub, hg x hx, H, I, T, d]

end YauGap.Geometry
