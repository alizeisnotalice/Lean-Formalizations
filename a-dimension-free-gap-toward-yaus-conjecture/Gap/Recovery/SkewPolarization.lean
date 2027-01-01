module

public import Gap.Recovery.RoundSkew
public import Gap.Recovery.TwoStress

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry
open scoped ContDiff InnerProductSpace

/-- Smooth symmetric tensors on the sphere represented as ambient
endomorphisms, extended by zero in the normal direction. -/
structure IsRoundSymmetricTensor {n : ℕ} (T : Amb n → End n) : Prop where
  smooth : ContDiff ℝ ∞ T
  tangent : ∀ x, ‖x‖ = Real.sqrt n → ∀ v, ⟪T x v, x⟫_ℝ = 0
  radial : ∀ x, ‖x‖ = Real.sqrt n → T x x = 0
  symmetric : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪T x u, v⟫_ℝ = ⟪u, T x v⟫_ℝ

theorem IsRoundSymmetricTensor.scalarMetric_sub {n : ℕ} (hn : 0 < n)
    {T : Amb n → End n} (hT : IsRoundSymmetricTensor T)
    {q : Amb n → ℝ} (hq : ContDiff ℝ ∞ q) :
    IsRoundSymmetricTensor (fun x => q x • proj x - T x) := by
  constructor
  · exact (hq.smul contDiff_proj).sub hT.smooth
  · intro x hx v
    change ⟪q x • proj x v - T x v, x⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, proj_tangent hn hx, hT.tangent x hx, mul_zero, sub_zero]
  · intro x hx
    change q x • proj x x - T x x = 0
    rw [proj_position_zero hn hx, hT.radial x hx, smul_zero, sub_zero]
  · intro x hx u v
    change ⟪q x • proj x u - T x u, v⟫_ℝ = ⟪u, q x • proj x v - T x v⟫_ℝ
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      proj_inner_swap, hT.symmetric x hx]

theorem round_tensor_green_scalarMetric_sub {n : ℕ} (hn : 0 < n)
    {T : Amb n → End n} (hT : IsRoundSymmetricTensor T)
    {q : Amb n → ℝ} (hq : ContDiff ℝ ∞ q)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ ∂round n) =
      (∫ x, q x * divS Y x ∂round n) +
      ∫ x, ⟪divTensor (fun y => q y • proj y - T y) x, Y x⟫_ℝ ∂round n := by
  let U : Amb n → End n := fun x => q x • proj x - T x
  have hU := hT.scalarMetric_sub hn hq
  let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hJ := J.continuous_of_finiteDimensional
  have hEq : (fun x => ⟪J (T x), J (covD Y x)⟫_ℝ) =ᵐ[round n]
      fun x => q x * divS Y x - ⟪J (U x), J (covD Y x)⟫_ℝ := by
    apply (round_support n).mono
    intro x hx
    change ⟪J (T x), J (covD Y x)⟫_ℝ = q x * divS Y x - ⟪J (U x), J (covD Y x)⟫_ℝ
    rw [show J (U x) = q x • J (proj x) - J (T x) by simp [U, map_sub, map_smul],
      inner_sub_left, real_inner_smul_left, tensorPair_proj_covD hn hx]
    ring
  change (∫ x, ⟪J (T x), J (covD Y x)⟫_ℝ ∂round n) = _
  rw [integral_congr_ae hEq, integral_sub,
    divTensor_green hn hU.smooth hY hYTan hU.tangent hU.radial hU.symmetric, sub_neg_eq_add]
  · exact round_integrable_of_continuous (hq.continuous.mul (contDiff_divS hY).continuous)
  · exact round_integrable_of_continuous ((hJ.comp hU.smooth.continuous).inner
      (hJ.comp (contDiff_covD hY).continuous))

set_option maxHeartbeats 600000 in
/-- Polarized skew-gradient identity with the second field an exact
one-form. The integrated Ricci identity eliminates a separate skew term. -/
theorem round_skew_polarized_exact {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : s ≠ 0)
    {Y : Amb n → Amb n} {F q p : Amb n → ℝ} {T U : Amb n → End n}
    (hY : ContDiff ℝ ∞ Y) (hF : ContDiff ℝ ∞ F)
    (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p)
    (hYTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0)
    (hT : IsRoundSymmetricTensor T) (hU : IsRoundSymmetricTensor U)
    (hqEq : ∀ x, ‖x‖ = Real.sqrt n → q x = -s * divS Y x)
    (hpEq : ∀ x, ‖x‖ = Real.sqrt n → p x = -s * lapS F x) :
    let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
    0 = -s⁻¹ * (∫ x, ⟪J (s • covD Y x + T x), J (s • hessS F x + U x)⟫_ℝ ∂round n)
      - s⁻¹ * (∫ x, q x * p x - ⟪J (T x), J (U x)⟫_ℝ ∂round n)
      - s * (∫ x, ⟪gradS F x, Y x⟫_ℝ ∂round n)
      + (∫ x, ⟪divTensor (fun y => q y • proj y - T y) x, gradS F x⟫_ℝ ∂round n)
      + ∫ x, ⟪divTensor (fun y => p y • proj y - U y) x, Y x⟫_ℝ ∂round n := by
  let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hJ := J.continuous_of_finiteDimensional
  have hg := contDiff_gradS hF
  have hG : ∀ x, ‖x‖ = Real.sqrt n → ⟪gradS F x, x⟫_ℝ = 0 :=
    fun x hx => proj_tangent hn hx _
  have hG₁ := round_tensor_green_scalarMetric_sub hn hT hq hg hG
  have hG₂ := round_tensor_green_scalarMetric_sub hn hU hp hY hYTan
  have hRic := round_mixed_bochner hn hF hY hYTan
  have hI (A B : Amb n → End n) (hA : Continuous A) (hB : Continuous B) :
      Integrable (fun x => ⟪J (A x), J (B x)⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((hJ.comp hA).inner (hJ.comp hB))
  have hYc := (contDiff_covD hY).continuous
  have hFc : Continuous (hessS F) := (contDiff_covD hg).continuous
  have hAE (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      q x * p x = s ^ 2 * (lapS F x * divS Y x) ∧
      s * (q x * lapS F x) = -(q x * p x) ∧
      s * (p x * divS Y x) = -(q x * p x) := by
    rw [hqEq x hx, hpEq x hx]
    constructor
    · ring
    constructor <;> ring
  have hQp : (∫ x, q x * p x ∂round n) = s ^ 2 * ∫ x, lapS F x * divS Y x ∂round n := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((round_support n).mono fun x hx => (hAE x hx).1)
  have hQt : s * (∫ x, q x * lapS F x ∂round n) = -(∫ x, q x * p x ∂round n) := by
    rw [← integral_const_mul, ← integral_neg]
    exact integral_congr_ae ((round_support n).mono fun x hx => (hAE x hx).2.1)
  have hPt : s * (∫ x, p x * divS Y x ∂round n) = -(∫ x, q x * p x ∂round n) := by
    rw [← integral_const_mul, ← integral_neg]
    exact integral_congr_ae ((round_support n).mono fun x hx => (hAE x hx).2.2)
  have hExpand :
      (∫ x, ⟪J (s • covD Y x + T x), J (s • hessS F x + U x)⟫_ℝ ∂round n) =
      s^2 * (∫ x, ⟪J (hessS F x), J (covD Y x)⟫_ℝ ∂round n) +
      s * (∫ x, ⟪J (T x), J (hessS F x)⟫_ℝ ∂round n) +
      s * (∫ x, ⟪J (U x), J (covD Y x)⟫_ℝ ∂round n) +
      ∫ x, ⟪J (T x), J (U x)⟫_ℝ ∂round n := by
    have hId (x : Amb n) :
        ⟪J (s • covD Y x + T x), J (s • hessS F x + U x)⟫_ℝ =
        s^2 * ⟪J (hessS F x), J (covD Y x)⟫_ℝ + s * ⟪J (T x), J (hessS F x)⟫_ℝ +
        s * ⟪J (U x), J (covD Y x)⟫_ℝ + ⟪J (T x), J (U x)⟫_ℝ := by
      rw [map_add, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (J (hessS F x)) (J (covD Y x)),
        real_inner_comm (J (U x)) (J (covD Y x))]
      ring
    simp_rw [hId]
    have h₁ := (hI (hessS F) (covD Y) hFc hYc).const_mul (s^2)
    have h₂ := (hI T (hessS F) hT.smooth.continuous hFc).const_mul s
    have h₃ := (hI U (covD Y) hU.smooth.continuous hYc).const_mul s
    have h₄ := hI T U hT.smooth.continuous hU.smooth.continuous
    have eq₁ := integral_add h₁ h₂
    have eq₂ := integral_add (h₁.add h₂) h₃
    have eq₃ := integral_add ((h₁.add h₂).add h₃) h₄
    simp only [Pi.add_apply] at eq₁ eq₂ eq₃
    rw [eq₃, eq₂, eq₁, integral_const_mul, integral_const_mul, integral_const_mul]
  have hSub : (∫ x, q x * p x - ⟪J (T x), J (U x)⟫_ℝ ∂round n) =
      (∫ x, q x * p x ∂round n) - ∫ x, ⟪J (T x), J (U x)⟫_ℝ ∂round n :=
    integral_sub (round_integrable_of_continuous (hq.continuous.mul hp.continuous))
      (hI T U hT.smooth.continuous hU.smooth.continuous)
  dsimp only
  rw [hExpand, hSub]
  field_simp
  change (∫ x, ⟪J (T x), J (hessS F x)⟫_ℝ ∂round n) =
    (∫ x, q x * lapS F x ∂round n) +
      ∫ x, ⟪divTensor (fun y => q y • proj y - T y) x, gradS F x⟫_ℝ ∂round n at hG₁
  change (∫ x, ⟪J (U x), J (covD Y x)⟫_ℝ ∂round n) =
    (∫ x, p x * divS Y x ∂round n) +
      ∫ x, ⟪divTensor (fun y => p y • proj y - U y) x, Y x⟫_ℝ ∂round n at hG₂
  change (∫ x, ⟪J (hessS F x), J (covD Y x)⟫_ℝ ∂round n) +
    (∫ x, ⟪gradS F x, Y x⟫_ℝ ∂round n) = ∫ x, lapS F x * divS Y x ∂round n at hRic
  linear_combination s^2 * hRic - hQp + s*hG₁ + s*hG₂ + hQt + hPt

end YauGap.Recovery
