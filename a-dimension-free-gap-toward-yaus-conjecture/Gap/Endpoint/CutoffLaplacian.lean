module

public import Gap.Endpoint.RoundResidual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem round_gradient_product {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f * g) = fun x => f x • gradS g x + g x • gradS f x := by
  funext x
  unfold gradS gradient
  change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => f y * g y) x)) =
    f x • proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ g x)) +
      g x • proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ f x))
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]

/-- The full product identity used in the absolute Laplacian argument of
(P:19), on the actual round sphere. -/
theorem round_squared_cutoff_laplacian
    (hn : 0 < n) {z ζ : Amb n → ℝ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS ((ζ * ζ) * (z * z)) x =
      2 * (ζ x) ^ 2 * z x * lapS z x +
        2 * (ζ x) ^ 2 * ‖gradS z x‖ ^ 2 +
        z x ^ 2 * lapS (ζ * ζ) x +
        8 * ζ x * z x * ⟪gradS ζ x, gradS z x⟫_ℝ := by
  have hζ2 : ContDiff ℝ ∞ (ζ * ζ) := hζ.mul hζ
  have hz2 : ContDiff ℝ ∞ (z * z) := hz.mul hz
  rw [round_laplacian_product hn hζ2 hz2 hx, round_laplacian_product hn hz hz hx,
    round_gradient_product hζ hζ, round_gradient_product hz hz,
    real_inner_self_eq_norm_sq]
  simp only [Pi.mul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Pointwise absorption of the derivative cross term in (P:19), retaining
both the positive gradient square and the absolute Laplacian of the obstacle
factor, with coefficients independent of the ambient dimension. -/
theorem round_cutoff_gradient_laplacian_absorption
    (hn : 0 < n) {z ζ : Amb n → ℝ} (hz : ContDiff ℝ ∞ z) (hζ : ContDiff ℝ ∞ ζ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hz0 : 0 ≤ z x) (hζ0 : 0 ≤ ζ x) :
    (ζ x) ^ 2 * ‖gradS z x‖ ^ 2 + 2 * (ζ x) ^ 2 * z x * |lapS z x| ≤
      lapS ((ζ * ζ) * (z * z)) x + 4 * (ζ x) ^ 2 * z x * max (-(lapS z x)) 0 +
        2 * ζ x * (z x) ^ 2 * |lapS ζ x| + 14 * (z x) ^ 2 * ‖gradS ζ x‖ ^ 2 := by
  have hinner := abs_real_inner_le_norm (gradS ζ x) (gradS z x)
  have hmix : -(‖gradS ζ x‖ * ‖gradS z x‖) ≤ ⟪gradS ζ x, gradS z x⟫_ℝ :=
    (abs_le.mp hinner).1
  have hmix' := mul_le_mul_of_nonneg_left hmix
    (show 0 ≤ 8 * ζ x * z x by positivity)
  have hcomplete :=
    sq_nonneg (ζ x * ‖gradS z x‖ - 4 * z x * ‖gradS ζ x‖)
  have hlower :
      -((ζ x) ^ 2 * ‖gradS z x‖ ^ 2 + 16 * (z x) ^ 2 * ‖gradS ζ x‖ ^ 2) ≤
        8 * ζ x * z x * ⟪gradS ζ x, gradS z x⟫_ℝ := by
    nlinarith only [hmix', hcomplete]
  have hAbs (t : ℝ) : |t| = t + 2 * max (-t) 0 := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht, max_eq_right (neg_nonpos.mpr ht)]
      ring
    · have ht' : t ≤ 0 := le_of_not_ge ht
      rw [abs_of_nonpos ht', max_eq_left (neg_nonneg.mpr ht')]
      ring
  have hcutoff := mul_le_mul_of_nonneg_left (neg_le_abs (lapS ζ x))
    (show 0 ≤ 2 * ζ x * z x ^ 2 by positivity)
  rw [round_squared_cutoff_laplacian hn hz hζ hx, round_laplacian_product hn hζ hζ hx,
    real_inner_self_eq_norm_sq, hAbs (lapS z x)]
  nlinarith only [hlower, hcutoff]

end YauGap.Endpoint
