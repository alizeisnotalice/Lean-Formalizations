module

public import Gap.Core.Smoothing.OrbitIntegral
public import Gap.Geometry.ProjectionFacts
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Polynomial kernels for simultaneous averaging of a mass and its stress -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace YauGap.Smoothing

variable {n : ℕ}

/-- Continuous linear trace on ambient endomorphisms. -/
def tr (n : ℕ) : End n →L[ℝ] ℝ :=
  ({ toFun := fun T : End n => LinearMap.trace ℝ (Amb n) T.toLinearMap
     map_add' := fun T U => by simp
     map_smul' := fun c T => by simp } : End n →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Real-linear adjoint. -/
def adj (n : ℕ) : End n →L[ℝ] End n :=
  ({ toFun := fun T => ContinuousLinearMap.adjoint T
     map_add' := fun T U => by simp
     map_smul' := fun c T => by simp } : End n →ₗ[ℝ] End n).toContinuousLinearMap

def push (L T : End n) : End n := L.comp (T.comp (adj n L))

theorem adj_inner (L : End n) (u v : Amb n) :
    ⟪adj n L u, v⟫_ℝ = ⟪u, L v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left L _ _

theorem adj_op (U : Orth n) : adj n (op U) = op U⁻¹ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adj_inner, ← op_inner U (op U⁻¹ v) w]
  have h : op U (op U⁻¹ v) = v := by
    change op (U * U⁻¹) v = _
    rw [mul_inv_cancel, op_one]; rfl
  rw [h]

theorem push_smul (b : ℝ) (L T : End n) :
    push (b • L) T = (b ^ 2) • push L T := by
  ext1 u
  simp only [push, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, sq]

def score (b : ℝ) (L : End n) := ((n+2 : ℕ) : ℝ) * b + tr n L

def peak (U : Orth n) := score 1 (op U) ^ 2

def scalarK (k : ℕ) (x y : Amb n) (L : End n) : ℝ :=
  weight x y L ^ 2 * score (weight x y L) (twist x y L) ^ (2*k)

def tensorK (k : ℕ) (x y : Amb n) (L T : End n) : End n :=
  score (weight x y L) (twist x y L) ^ (2*k) • push (twist x y L) T

theorem score_smul (b : ℝ) (L : End n) :
    score b (b • L) = b * score 1 L := by
  rw [score, score, map_smul, smul_eq_mul]
  ring

theorem scalarK_nonneg (k : ℕ) (x y : Amb n) (L : End n) : 0 ≤ scalarK k x y L := by
  unfold scalarK
  rw [pow_mul]
  positivity

theorem tensorK_eq (k : ℕ) (x y : Amb n) (U : Orth n) (T : End n) :
    tensorK k x y (op U) T =
      scalarK k x y (op U) • push (op (turn x y U)) T := by
  rw [tensorK, scalarK, twist_factor, push_smul, smul_smul, mul_comm]

theorem twist_combined (x : Amb n) (V U : Orth n) :
    twist x (op V x) (op (V * U)) =
      weight x x (op U) • op (V * turn x x U) := by
  rw [twist_cov, twist_factor, op_mul]
  ext1 v
  rw [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_apply,
    ContinuousLinearMap.comp_apply]

theorem scalarK_cov (k : ℕ) (x : Amb n) (V U : Orth n) :
    scalarK k x (op V x) (op (V*U)) =
      weight x x (op U) ^ (2*k+2) * peak (V * turn x x U) ^ k := by
  rw [scalarK, weight_cov, twist_combined, score_smul, mul_pow, peak, ← pow_mul, pow_add]
  ring

theorem tensorK_cov (k : ℕ) (x : Amb n) (V U : Orth n) (T : End n) :
    tensorK k x (op V x) (op (V*U)) T =
      (weight x x (op U) ^ (2*k+2) * peak (V * turn x x U) ^ k) •
        push (op (V * turn x x U)) T := by
  rw [tensorK, weight_cov, twist_combined, score_smul, push_smul, smul_smul, mul_pow,
    peak, ← pow_mul, pow_add]
  congr 1
  ring

section Smooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F → Amb n} {L T : F → End n} {b : F → ℝ}

theorem smooth_score (hb : ContDiff ℝ ∞ b) (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun t => score (b t) (L t)) :=
  (contDiff_const.mul hb).add ((tr n).contDiff.comp hL)

theorem smooth_push (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun t => push (L t) (T t)) :=
  hL.clm_comp (hT.clm_comp ((adj n).contDiff.comp hL))

theorem smooth_scalarK (k : ℕ) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun t => scalarK k (x t) (y t) (L t)) :=
  ((smooth_weight hx hy hL).pow 2).mul
    ((smooth_score (smooth_weight hx hy hL) (smooth_twist hx hy hL)).pow (2*k))

theorem smooth_tensorK (k : ℕ) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun t => tensorK k (x t) (y t) (L t) (T t)) :=
  ((smooth_score (smooth_weight hx hy hL) (smooth_twist hx hy hL)).pow (2*k)).smul
    (smooth_push (smooth_twist hx hy hL) hT)

end Smooth

theorem continuous_peak (n : ℕ) : Continuous (peak (n := n)) :=
  (continuous_const.add ((tr n).continuous.comp (continuous_op n))).pow 2

end YauGap.Smoothing
