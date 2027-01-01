module

public import Gap.Core.Smoothing.Action
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module

/-! # A polynomial numerator for spherical transport

Multiplying a reflection by the squared length of its normal removes
the coordinate singularity, including at the diagonal. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace YauGap.Smoothing

variable {n : ℕ}

/-- Squared displacement. -/
def weight (x y : Amb n) (L : End n) := ⟪L x - y, L x - y⟫_ℝ

/-- Polynomial numerator of the isometry carrying x to y. -/
def twist (x y : Amb n) (L : End n) : End n :=
  let z := L x - y
  weight x y L • L - (2:ℝ) • ((innerSL ℝ z).smulRight z).comp L

theorem twist_apply (x y : Amb n) (L : End n) (v : Amb n) :
    twist x y L v = weight x y L • L v - (2:ℝ) • (⟪L x - y, L v⟫_ℝ • (L x - y)) := rfl

theorem weight_eq (x y : Amb n) (L : End n) :
    weight x y L = ‖L x - y‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem weight_nonneg (x y : Amb n) (L : End n) : 0 ≤ weight x y L := by
  rw [weight_eq]
  exact sq_nonneg _

theorem weight_cov (x y : Amb n) (V U : Orth n) :
    weight x (op V y) (op (V * U)) = weight x y (op U) := by
  simp only [weight, op_mul, ContinuousLinearMap.comp_apply, ← map_sub, op_inner]

theorem twist_cov (x y : Amb n) (V U : Orth n) :
    twist x (op V y) (op (V * U)) = (op V).comp (twist x y (op U)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [twist_apply, weight_cov, ContinuousLinearMap.comp_apply, twist_apply]
  simp only [op_mul, ContinuousLinearMap.comp_apply, ← map_sub, op_inner]
  simp only [map_sub, map_smul]

/-- On the diagonal the normal vanishes and the isometry is just U. -/
def turn (x y : Amb n) (U : Orth n) : Orth n :=
  liftIso (ℝ ∙ (op U x - y))ᗮ.reflection * U

theorem turn_apply (x y : Amb n) (U : Orth n) (v : Amb n) :
    op (turn x y U) v = (ℝ ∙ (op U x - y))ᗮ.reflection (op U v) := by
  rw [turn, op_mul, ContinuousLinearMap.comp_apply, liftIso_apply]

theorem turn_sends {x y : Amb n} (h : ‖x‖ = ‖y‖) (U : Orth n) :
    op (turn x y U) x = y := by
  rw [turn_apply, Submodule.reflection_sub ((op_norm U x).trans h)]

theorem twist_factor (x y : Amb n) (U : Orth n) :
    twist x y (op U) = weight x y (op U) • op (turn x y U) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [twist_apply, smul_apply, turn_apply, weight_eq]
  let z := op U x - y
  change ‖z‖ ^ 2 • op U v - (2:ℝ) • (⟪z, op U v⟫_ℝ • z) =
    ‖z‖ ^ 2 • (ℝ ∙ z)ᗮ.reflection (op U v)
  by_cases hz : z = 0
  · simp [hz]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  simp only [show (RCLike.ofReal ‖z‖ : ℝ) = ‖z‖ from rfl, two_smul, neg_sub, smul_sub, smul_add, smul_smul,
    mul_div_cancel₀ _ hn, two_mul, add_smul]

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F → Amb n} {L : F → End n}

theorem smooth_weight (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (fun t => weight (x t) (y t) (L t)) := by
  have hz := (hL.clm_apply hx).sub hy
  exact hz.inner ℝ hz

theorem smooth_twist (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (fun t => twist (x t) (y t) (L t)) := by
  have hz := (hL.clm_apply hx).sub hy
  have ht : ContDiff ℝ ∞ (fun t => innerSL ℝ (L t (x t) - y t)) :=
    (innerSL ℝ).contDiff.comp hz
  exact ((smooth_weight hx hy hL).smul hL).sub
    ((contDiff_const (c := (2:ℝ))).smul ((ht.smulRight hz).clm_comp hL))

end Smooth

end YauGap.Smoothing
