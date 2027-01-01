module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Algebraic and integral steps in the corrected Hessian identity -/

@[expose] public noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace YauGap.Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise expansion of the corrected Hessian square with its defect. -/
theorem corrected_norm_expand (s k : ℝ) (H B : V) :
    ‖s • H + k • B‖ ^ 2 + k ^ 2 * (1 - ‖B‖ ^ 2) =
      s ^ 2 * ‖H‖ ^ 2 + 2 * s * k * ⟪H, B⟫_ℝ + k ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Rewrite the mixed term using the identity `B = I - A` and the trace of
`H`. The trace relation is pointwise on each actual tangent space. -/
theorem corrected_norm_at_charge (s d : ℝ) (H I A : V)
    (htrace : ⟪H, I⟫_ℝ = d) :
    ‖s • H + (-s * d) • (I - A)‖ ^ 2 + (-s * d) ^ 2 * (1 - ‖I - A‖ ^ 2) =
      s ^ 2 * (‖H‖ ^ 2 - d ^ 2) + 2 * s ^ 2 * d * ⟪H, A⟫_ℝ := by
  rw [corrected_norm_expand, inner_sub_right, htrace]
  ring

/-- Algebraic trace cancellation for `Z = s H + ρg B` when `tr B = 1` and
`ρg = -s Δf`. -/
theorem corrected_trace_zero (tr : V →ₗ[ℝ] ℝ) (s r d : ℝ) (H B : V)
    (hH : tr H = d) (hB : tr B = 1) (hg : r = -s * d) :
    tr (s • H + r • B) = 0 := by
  simp only [map_add, map_smul, smul_eq_mul, hH, hB, hg]
  ring

/-- Integration of the identity once the scalar integrated Bochner formula,
mixed integration by parts, and charge covariance have been proved. All three
analytic inputs are explicit. -/
theorem corrected_integral_of_bochner {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (s energy covariance : ℝ) (H I A : X → V) (d : X → ℝ)
    (htrace : ∀ᵐ x ∂ω, ⟪H x, I x⟫_ℝ = d x)
    (hBochnerIntegrable : Integrable (fun x => ‖H x‖ ^ 2 - d x ^ 2) ω)
    (hMixedIntegrable : Integrable (fun x => d x * ⟪H x, A x⟫_ℝ) ω)
    (hBochner : (∫ x, ‖H x‖ ^ 2 - d x ^ 2 ∂ω) = -covariance / s)
    (hMixed : s * (∫ x, d x * ⟪H x, A x⟫_ℝ ∂ω) = energy)
    (hs : s ≠ 0) :
    (∫ x, (‖s • H x + (-s * d x) • (I x - A x)‖ ^ 2 +
          (-s * d x) ^ 2 * (1 - ‖I x - A x‖ ^ 2)) ∂ω) =
      2 * s * (energy - covariance / 2) := by
  calc
    _ = ∫ x, (s ^ 2 * (‖H x‖ ^ 2 - d x ^ 2) +
        (2 * s ^ 2) * (d x * ⟪H x, A x⟫_ℝ)) ∂ω := by
      apply integral_congr_ae
      filter_upwards [htrace] with x hx
      rw [corrected_norm_at_charge _ _ _ _ _ hx, mul_assoc (2 * s ^ 2)]
    _ = s ^ 2 * (∫ x, ‖H x‖ ^ 2 - d x ^ 2 ∂ω) +
        (2 * s ^ 2) * (∫ x, d x * ⟪H x, A x⟫_ℝ ∂ω) := by
      rw [integral_add (hBochnerIntegrable.const_mul _) (hMixedIntegrable.const_mul _)]
      rw [integral_const_mul, integral_const_mul]
    _ = _ := by
      rw [hBochner, show (2 * s ^ 2) * (∫ x, d x * ⟪H x, A x⟫_ℝ ∂ω) =
          2 * s * energy by rw [← hMixed]; ring]
      field_simp
      ring

/-- A nonnegative mixed term in the decomposition for the resolvent implies
both quadratic-form contractions. -/
theorem contraction_of_cross_nonneg (energyLeft energyRight mixed energyTotal : ℝ)
    (hLeft : 0 ≤ energyLeft) (hRight : 0 ≤ energyRight) (hMixed : 0 ≤ mixed)
    (hTotal : energyTotal = energyLeft + 2 * mixed + energyRight) :
    energyLeft ≤ energyTotal ∧ energyRight ≤ energyTotal := by
  constructor
  · calc
      energyLeft ≤ energyLeft + 2 * mixed + energyRight := by linarith
      _ = energyTotal := hTotal.symm
  · calc
      energyRight ≤ energyLeft + 2 * mixed + energyRight := by linarith
      _ = energyTotal := hTotal.symm

end YauGap.Geometry
