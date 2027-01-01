module
public import Gap.Core.RankOne.Rotate
public import Gap.Angular.TensorColumnEnergy

/-! # Tangent projection commutes with Lie differentiation -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def tangent (Y : Amb n → Amb n) (x : Amb n) := proj x (Y x)

theorem project_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u : Amb n) :
    ‖proj x u‖ ≤ ‖u‖ := by
  have h := abs_real_inner_le_norm (proj x u) u
  rw [inner_proj_norm hn hx,abs_of_nonneg (sq_nonneg _)] at h
  nlinarith only [h,norm_nonneg (proj x u),norm_nonneg u]

theorem tangent_eq {Y : Amb n → Amb n} {x : Amb n} (hy : ⟪Y x,x⟫_ℝ = 0) :
    tangent Y x = Y x := by
  rw [tangent,proj_apply,real_inner_comm (Y x) x,hy,zero_smul,smul_zero,sub_zero]

theorem tangent_contDiff {Y : Amb n → Amb n} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (tangent Y) := contDiff_proj.clm_apply hy

theorem rotate_tangent (g : TensorRotationGroup n) (Y : Amb n → Amb n) (x : Amb n) :
    rotateVector g (tangent Y) x = proj x (rotateVector g Y x) := by
  have he : ((star g : TensorRotationGroup n) : End n) ((g : End n) x) = x :=
    (Unitary.linearIsometryEquiv g).symm_apply_apply x
  have h := proj_rotate (star g) ((g : End n) x) (Y ((g : End n) x))
  rw [he] at h
  exact h.symm

theorem lie_tangent (a b x : Amb n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    vectorLieDerivative (planeKilling a b) (tangent Y) x =
      proj x (vectorLieDerivative (planeKilling a b) Y x) := by
  have h1 := coordinateRotation_vector_derivative_zero a b x (tangent_contDiff hY)
  have h2 := (proj x).hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_vector_derivative_zero a b x hY)
  simp_rw [rotate_tangent] at h1
  exact h1.unique h2

theorem horizontal (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {Y : Amb n → Amb n} (hy : ⟪Y x,x⟫_ℝ = 0) (b : Amb n) :
    proj x (vectorLieDerivative (planeKilling x b) Y x) = (n:ℝ) • covD Y x b := by
  have hx2 : ⟪x,x⟫_ℝ = (n:ℝ) := by
    rw [real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (by positivity)]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hp : proj x x = 0 := by
    rw [proj_apply,hx2,inv_smul_smul₀ hn',sub_self]
  have hk : planeKilling x b x = (n:ℝ) • proj x b := by
    rw [planeKilling_apply,hx2,real_inner_comm x b,proj_apply,smul_sub,smul_inv_smul₀ hn']
  unfold vectorLieDerivative
  rw [hk,map_smul,map_sub,map_smul,planeKilling_apply,real_inner_comm (Y x) x,hy,zero_smul,
    map_sub,map_zero,map_smul,hp,smul_zero,sub_zero,sub_zero]
  rfl

end YauGap.RankOne
