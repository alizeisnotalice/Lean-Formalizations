module
public import Gap.Selection.RotationTensorLevelJet
public import Gap.Core.RankOne.Levels
public import Gap.Geometry.LocalChargeDualM16

/-! # Scalar heat realized on the one-dimensional invariant tensor space -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval

def normalizedId (n : ℕ) : End n := (Real.sqrt ((n:ℝ)+2))⁻¹ • (1 : End n)

def lift (f : Amb n → ℝ) (x : Amb n) := f x • normalizedId n

theorem identity_sq (n : ℕ) : hsSq (1 : End n) = (n:ℝ)+2 := by
  rw [hsSq_eq_sum_columns]
  simp

theorem id_norm (n : ℕ) : ‖tc (normalizedId n)‖ = 1 := by
  have he : ‖tc (1 : End n)‖ = Real.sqrt ((n:ℝ)+2) := by
    rw [← identity_sq n,hsSq,Real.sqrt_sq (norm_nonneg _)]
  unfold normalizedId
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((n:ℝ)+2))⁻¹),
    he,inv_mul_cancel₀ (by positivity)]

theorem id_sq (r : ℝ) : hsSq (r • normalizedId n) = r^2 := by
  rw [hsSq,map_smul,norm_smul,id_norm,mul_one,Real.norm_eq_abs,sq_abs]

def scalarPart (n : ℕ) : End n →L[ℝ] ℝ :=
  (innerSL ℝ (tc (normalizedId n))).comp Geometry.tensorCoordinates.toContinuousLinearMap

theorem scalarPart_inner (T : End n) :
    scalarPart n T = ⟪tc (normalizedId n),tc T⟫_ℝ := rfl

theorem scalarPart_le (T : End n) : |scalarPart n T| ≤ ‖tc T‖ := by
  rw [scalarPart_inner]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [id_norm,one_mul])

theorem scalarPart_eq (T : End n) :
    scalarPart n T = (Real.sqrt ((n:ℝ)+2))⁻¹ * LinearMap.trace ℝ (Amb n) T.toLinearMap := by
  rw [scalarPart_inner,normalizedId,map_smul,real_inner_smul_left,real_inner_comm,
    tensor_inner_eq_trace _ _ (by intro a b; rfl)]
  rfl

theorem scalarPart_comm (T U : End n) : scalarPart n (T*U) = scalarPart n (U*T) := by
  rw [scalarPart_eq,scalarPart_eq]
  congr 1
  exact LinearMap.trace_comp_comm' U.toLinearMap T.toLinearMap

theorem scalarPart_lift (f : Amb n → ℝ) (x : Amb n) : scalarPart n (lift f x) = f x := by
  rw [scalarPart_inner,lift,map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,id_norm,
    one_pow,mul_one]

end YauGap.Components
