module

public import Gap.Core.Smoothing.Kernel

/-! # Simultaneous rotation formula, including singular initial atoms -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YauGap.Smoothing
variable {n : ℕ}

section Continuous
variable {F : Type*} [TopologicalSpace F] {x y : F → Amb n} {L T : F → End n}

@[fun_prop] theorem continuous_push (hL : Continuous L) (hT : Continuous T) :
    Continuous (fun t => push (L t) (T t)) := by
  exact hL.clm_comp (hT.clm_comp ((adj n).continuous.comp hL))

theorem continuous_weights (hx : Continuous x) (hy : Continuous y) (hL : Continuous L) :
    Continuous (fun t => weight (x t) (y t) (L t)) := by
  have hz := (hL.clm_apply hx).sub hy
  exact hz.inner hz

theorem continuous_twist (hx : Continuous x) (hy : Continuous y) (hL : Continuous L) :
    Continuous (fun t => twist (x t) (y t) (L t)) := by
  have hz := (hL.clm_apply hx).sub hy
  have hi : Continuous (fun t => innerSL ℝ (L t (x t) - y t)) :=
    (innerSL ℝ).continuous.comp hz
  have hR := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp hi).clm_apply hz
  exact ((continuous_weights hx hy hL).smul hL).sub
    ((continuous_const (y := (2:ℝ))).smul (hR.clm_comp hL))

theorem continuous_score_twist (hx : Continuous x) (hy : Continuous y) (hL : Continuous L) :
    Continuous (fun t => score (weight (x t) (y t) (L t)) (twist (x t) (y t) (L t))) :=
  (continuous_const.mul (continuous_weights hx hy hL)).add
    ((tr n).continuous.comp (continuous_twist hx hy hL))

@[fun_prop] theorem continuous_scalarK (k : ℕ) (hx : Continuous x) (hy : Continuous y)
    (hL : Continuous L) : Continuous (fun t => scalarK k (x t) (y t) (L t)) :=
  ((continuous_weights hx hy hL).pow 2).mul ((continuous_score_twist hx hy hL).pow (2*k))

@[fun_prop] theorem continuous_tensorK (k : ℕ) (hx : Continuous x) (hy : Continuous y)
    (hL : Continuous L) (hT : Continuous T) :
    Continuous (fun t => tensorK k (x t) (y t) (L t) (T t)) :=
  ((continuous_score_twist hx hy hL).pow (2*k)).smul
    (continuous_push (continuous_twist hx hy hL) hT)

end Continuous

theorem shifted_turn (x : Amb n) (V U : Orth n) :
    op (V * turn x x U) x = op V x := by
  rw [op_mul, ContinuousLinearMap.comp_apply, turn_sends rfl]

/-- Scalar transfer against every continuous test. -/
theorem transfer_mass (hn : 0 < n) (k : ℕ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : Continuous f) :
    (∫ y, ∫ U, scalarK k x y (op U) * f y ∂H n ∂round n) =
      orbitMass n (2*k+2) * ∫ V, peak V ^ k * f (op V x) ∂H n := by
  rw [← orbitMass_eq hx]
  refine orbit_integral hn hx ?_ _ _ (turn x x) ?_
  · exact (continuous_scalarK k continuous_const continuous_fst
      ((continuous_op n).comp continuous_snd)).mul (hf.comp continuous_fst)
  · intro V U
    rw [scalarK_cov, shifted_turn, mul_assoc]

/-- Tensor transfer with the identical weight and scalar factor. -/
theorem transfer_tensor (hn : 0 < n) (k : ℕ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (T : End n) {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    (∫ y, ∫ U, f y (tensorK k x y (op U) T) ∂H n ∂round n) =
      orbitMass n (2*k+2) * ∫ V, peak V ^ k * f (op V x) (push (op V) T) ∂H n := by
  rw [← orbitMass_eq hx]
  refine orbit_integral hn hx ?_ _ _ (turn x x) ?_
  · exact (hf.comp continuous_fst).clm_apply (continuous_tensorK k continuous_const
      continuous_fst ((continuous_op n).comp continuous_snd) continuous_const)
  · intro V U
    rw [tensorK_cov, shifted_turn, map_smul, smul_eq_mul, mul_assoc]

end YauGap.Smoothing
