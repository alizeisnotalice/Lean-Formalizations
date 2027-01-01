module
public import Gap.Core.Components.Dual

/-! # Preservation of the normalized identity summand by the genuine rotation heat -/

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

theorem rotate_lift (g : TensorRotationGroup n) (F : Amb n → ℝ) (x : Amb n) :
    rotateTensor g (lift F) x = lift F ((g : End n) x) := by
  ext1 z
  have h : (star g : End n) ((g : End n) z) = z :=
    (Unitary.linearIsometryEquiv g).symm_apply_apply z
  rw [rotateTensor_apply]
  let c := (Real.sqrt ((n:ℝ)+2))⁻¹
  change (star g : End n) (F ((g : End n) x) • c • (g : End n) z) = F ((g : End n) x) • c • z
  rw [map_smul,map_smul,h]

theorem heat_lift (hn : 0 < n) (t : NNReal) (f : Amb n → ℝ) :
    tensorRotationHeat hn t (lift f) = lift (scalarRotationHeat hn t f) := by
  funext x
  unfold tensorRotationHeat
  simp_rw [rotate_lift]
  unfold lift scalarRotationHeat
  rw [integral_smul_const]

def primitive (hn : 0 < n) (L : ℝ) (f : Amb n → ℝ) (x : Amb n) :=
  ∫ l in 0..L, scalarRotationHeat hn l.toNNReal f x

theorem primitive_lift (hn : 0 < n) (L : ℝ) (f : Amb n → ℝ) :
    tensorHeatPrimitive hn L (lift f) = lift (primitive hn L f) := by
  funext x
  unfold tensorHeatPrimitive
  simp_rw [heat_lift]
  unfold lift primitive
  rw [intervalIntegral.integral_smul_const]

theorem primitive_smooth (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive hn L f) := by
  have hh := (scalarPart n).contDiff.comp (tensorHeatPrimitive_smooth hn hL (lift_smooth hf))
  rw [primitive_lift,show scalarPart n ∘ lift (primitive hn L f) = primitive hn L f from
    funext (scalarPart_lift _)] at hh
  exact hh

theorem primitive_H1 (hn : 0 < n) {t L N : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (hf : ContDiff ℝ ∞ f) (hN : 0 ≤ N) (hDual : DualBound t f N) :
    Real.sqrt (scalarFirstEnergy t (primitive hn L f)) ≤ (2+L/t)*N := by
  have hh := tensorHeatPrimitive_dual_to_H1 hn (lift_smooth hf) hL ht hN
    (hDual.to_tensor hn ht.le hN)
  rwa [primitive_lift,isometry hn t (primitive_smooth hn hL hf)] at hh

end YauGap.Components
