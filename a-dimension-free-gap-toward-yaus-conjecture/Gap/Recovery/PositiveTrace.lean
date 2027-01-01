module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Recovery

open MeasureTheory
open scoped InnerProductSpace

/-- Taking the scalar test `Y²/(u+ε)` in the Green identity uses precisely
the dimension-independent completed square in this inequality. -/
theorem positiveTrace_square {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (dY du : V) (Y u ε a : ℝ) (hu : 0 ≤ u) (hε : 0 < ε) (ha : 0 ≤ a) :
    a * u * (Y ^ 2 / (u + ε)) +
      2 * (Y / (u + ε)) * ⟪dY, du⟫_ℝ -
      (Y / (u + ε)) ^ 2 * ‖du‖ ^ 2 ≤ a * Y ^ 2 + ‖dY‖ ^ 2 := by
  have hShift : 0 < u + ε := by positivity
  have hMass : a * u * (Y ^ 2 / (u + ε)) ≤ a * Y ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hShift]
    nlinarith [mul_nonneg ha (mul_nonneg (sq_nonneg Y) hε.le)]
  have hNonneg : 0 ≤ ‖dY - (Y / (u + ε)) • du‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hNonneg
  nlinarith only [hMass, hNonneg]

/-- Integrated positive trace estimate from the weak Green test. The input
`hGreen` is the equation for a solution of `(a − Δ)u = f`, tested against
`Y²/(u+ε)`, with the derivative of the quotient written out. -/
theorem positiveTrace_from_green
    {M V : Type*} [MeasurableSpace M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ω : Measure M) (f u Y : M → ℝ) (du dY : M → V) (a B : ℝ)
    (hf : ∀ᵐ x ∂ω, 0 ≤ f x) (hu : ∀ᵐ x ∂ω, 0 ≤ u x ∧ u x ≤ B)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hValue : Integrable (fun x => f x * Y x ^ 2) ω)
    (hEnergy : Integrable (fun x => a * Y x ^ 2 + ‖dY x‖ ^ 2) ω)
    (hQuot : ∀ ε > 0, Integrable (fun x => f x * (Y x ^ 2 / (u x + ε))) ω)
    (hTest : ∀ ε > 0, Integrable (fun x =>
      a * u x * (Y x ^ 2 / (u x + ε)) +
      2 * (Y x / (u x + ε)) * ⟪dY x, du x⟫_ℝ -
      (Y x / (u x + ε)) ^ 2 * ‖du x‖ ^ 2) ω)
    (hGreen : ∀ ε > 0,
      (∫ x, f x * (Y x ^ 2 / (u x + ε)) ∂ω) =
      ∫ x, a * u x * (Y x ^ 2 / (u x + ε)) +
        2 * (Y x / (u x + ε)) * ⟪dY x, du x⟫_ℝ -
        (Y x / (u x + ε)) ^ 2 * ‖du x‖ ^ 2 ∂ω) :
    (∫ x, f x * Y x ^ 2 ∂ω) ≤ B * ∫ x, a * Y x ^ 2 + ‖dY x‖ ^ 2 ∂ω := by
  have hAt : ∀ ε > 0, (∫ x, f x * Y x ^ 2 ∂ω) ≤
      (B + ε) * ∫ x, a * Y x ^ 2 + ‖dY x‖ ^ 2 ∂ω := by
    intro ε hε
    have hEnergyUpper :
        (∫ x, f x * (Y x ^ 2 / (u x + ε)) ∂ω) ≤
          ∫ x, a * Y x ^ 2 + ‖dY x‖ ^ 2 ∂ω := by
      rw [hGreen ε hε]
      exact integral_mono_ae (hTest ε hε) hEnergy <| hu.mono fun x hx =>
        positiveTrace_square (dY x) (du x) (Y x) (u x) ε a hx.1 hε ha
    have hComparison : (∫ x, f x * Y x ^ 2 ∂ω) ≤
        ∫ x, (B + ε) * (f x * (Y x ^ 2 / (u x + ε))) ∂ω := by
      refine integral_mono_ae hValue ((hQuot ε hε).const_mul _) ?_
      filter_upwards [hf, hu] with x hfx hux
      have hShift : 0 < u x + ε := by linarith [hux.1]
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hShift]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_right hux.2 ε)
        (mul_nonneg hfx (sq_nonneg (Y x)))]
    rw [integral_const_mul] at hComparison
    exact hComparison.trans
      (mul_le_mul_of_nonneg_left hEnergyUpper (add_nonneg hB hε.le))
  apply le_of_forall_pos_le_add
  intro δ hδ
  let energy := ∫ x, a * Y x ^ 2 + ‖dY x‖ ^ 2 ∂ω
  have hEnergyNonneg : 0 ≤ energy := integral_nonneg fun x =>
    add_nonneg (mul_nonneg ha (sq_nonneg _)) (sq_nonneg _)
  let ε := δ / (energy + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hSmall : ε * energy ≤ δ := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < energy + 1 by positivity)]
    nlinarith
  have h := hAt ε hε
  change (∫ x, f x * Y x ^ 2 ∂ω) ≤ (B + ε) * energy at h
  change (∫ x, f x * Y x ^ 2 ∂ω) ≤ B * energy + δ
  linarith

end YauGap.Recovery
