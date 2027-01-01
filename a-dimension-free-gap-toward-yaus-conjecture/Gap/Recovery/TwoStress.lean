module

public import Gap.Recovery.Skew
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory
open scoped BigOperators

theorem tensorPair_comm {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℝ) :
    tensorPair U V = tensorPair V U := by
  simp only [tensorPair, mul_comm]

theorem tensorPair_sub_left {ι : Type*} [Fintype ι] (U V W : Matrix ι ι ℝ) :
    tensorPair (U - V) W = tensorPair U W - tensorPair V W := by
  simp only [tensorPair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem tensorPair_smul_left {ι : Type*} [Fintype ι] (a : ℝ) (U V : Matrix ι ι ℝ) :
    tensorPair (a • U) V = a * tensorPair U V := by
  simp only [tensorPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem tensorPair_smul_right {ι : Type*} [Fintype ι] (a : ℝ) (U V : Matrix ι ι ℝ) :
    tensorPair U (a • V) = a * tensorPair U V := by
  rw [tensorPair_comm, tensorPair_smul_left, tensorPair_comm V U]

/-- The scalar contraction in the linear coefficient of (M.2). -/
theorem twoStress_trace_cross {ι : Type*} [Fintype ι] (B U : Matrix ι ι ℝ)
    (ρ b F L w p : ℝ) :
    (F * (ρ * w - p) - L * (ρ * b)) * (ρ * b) -
      tensorPair (F • ((ρ * w) • B - U) - L • ((ρ * b) • B)) ((ρ * b) • B) =
    ρ ^ 2 * b * (F * w - L * b) * (1 - tensorSq B) -
      F * ρ * b * (p - tensorPair B U) := by
  simp only [tensorPair_smul_right, tensorPair_smul_left, tensorPair_sub_left, tensorSq]
  rw [tensorPair_comm U B]
  ring

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first derivative terms after the stationary product rule
div(ρ b A) = ρ A db and the single symmetry of A. -/
theorem twoStress_div_cross (R A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (divR : V →ₗ[ℝ] ℝ) (dF dL db : V) (F L ρ b : ℝ)
    (hA : A dL dF = A dF dL) :
    (F * divR dF + R dF dF - L * (ρ * A db dF) - ρ * b * A dL dF) +
      ρ * A db (F • dL - L • dF) =
    F * divR dF + R dF dF +
      ρ * (A (F • db - b • dF) dL - 2 * L * A db dF) := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hA]
  ring

/-- Resolvent product rule (M.4) for the general transfer parameter δ. -/
theorem resolvent_product_cross (δ F G b : ℝ) (dF dG db : V)
    (hδ : δ ≠ 0) (hCharge : δ * b = G - F)
    (hDerivative : δ • db = dG - dF) :
    F • db - b • dF = δ⁻¹ • (F • dG - G • dF) := by
  have hDb : db = δ⁻¹ • (dG - dF) := by
    rw [← hDerivative, ← mul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hB : b = δ⁻¹ * (G - F) := by
    rw [← hCharge, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  simp only [hDb, hB, smul_sub, smul_smul]
  module

end

/-- Use the skew identity at r = ±1 to retain the linear coefficient. -/
theorem twoStress_cancel_quadratic (s H hConst hQuad X trace θ divTerm : ℝ)
    (hs : s ≠ 0)
    (hPlus : H = hConst + (-2 * X - 2 * trace - 2 * s ^ 2 * θ + 2 * s * divTerm) + hQuad)
    (hMinus : H = hConst - (-2 * X - 2 * trace - 2 * s ^ 2 * θ + 2 * s * divTerm) + hQuad) :
    0 = -s⁻¹ * X - s⁻¹ * trace - s * θ + divTerm := by
  field_simp
  linear_combination (hPlus - hMinus) / 4

/-- The two exact volume terms of the scalar polarisation. -/
theorem integral_twoStress_trace_cross {M ι : Type*} [MeasurableSpace M] [Fintype ι]
    (ω : Measure M) (ρ b F L w p : M → ℝ) (B U : M → Matrix ι ι ℝ)
    (hDef : Integrable (fun x => ρ x ^ 2 * b x * (F x * w x - L x * b x) *
      (1 - tensorSq (B x))) ω)
    (hTrace : Integrable (fun x => F x * ρ x * b x *
      (p x - tensorPair (B x) (U x))) ω) :
    (∫ x, (F x * (ρ x * w x - p x) - L x * (ρ x * b x)) * (ρ x * b x) -
        tensorPair (F x • ((ρ x * w x) • B x - U x) - L x • ((ρ x * b x) • B x))
          ((ρ x * b x) • B x) ∂ω) =
      (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) * (1 - tensorSq (B x)) ∂ω) -
      (∫ x, F x * ρ x * b x * (p x - tensorPair (B x) (U x)) ∂ω) := by
  simp_rw [twoStress_trace_cross]
  exact integral_sub hDef hTrace

end YauGap.Recovery
