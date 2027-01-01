module

public import Gap.Geometry.TensorHeatAction
public import Gap.Core.Smoothing.Action

/-! # Intrinsic derivative covariance for each rotation of the physical sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ}

theorem proj_rotate (g : TensorRotationGroup n) (x u : Amb n) :
    proj ((g : End n) x) ((g : End n) u) = (g : End n) (proj x u) := by
  simp only [proj_apply, Unitary.inner_map_map, map_sub, map_smul]

/-- Pullback of a spherical tangent vector field by an ambient orthogonal map. -/
def rotateVector (g : TensorRotationGroup n) (Y : Amb n → Amb n) (x : Amb n) : Amb n :=
  (star g : End n) (Y ((g : End n) x))

theorem contDiff_rotateVector (g : TensorRotationGroup n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (rotateVector g Y) :=
  (star g : End n).contDiff.comp (hY.comp (g : End n).contDiff)

theorem fderiv_rotateVector (g : TensorRotationGroup n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    fderiv ℝ (rotateVector g Y) x =
      (star g : End n) * fderiv ℝ Y ((g : End n) x) * (g : End n) := by
  have h1 := (hY.differentiable (by simp) ((g : End n) x)).hasFDerivAt
  have h2 := (star g : End n).hasFDerivAt.comp x (h1.comp x ((g : End n).hasFDerivAt))
  have h3 : (star g : End n).comp ((fderiv ℝ Y ((g : End n) x)).comp (g : End n)) =
      (star g : End n) * fderiv ℝ Y ((g : End n) x) * (g : End n) := by
    ext1 y
    rfl
  change HasFDerivAt (rotateVector g Y)
    ((star g : End n).comp ((fderiv ℝ Y ((g : End n) x)).comp (g : End n))) x at h2
  rw [h2.fderiv, h3]

theorem tangent_rotateVector (g : TensorRotationGroup n)
    {Y : Amb n → Amb n}
    (hTan : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ⟪Y z,z⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪rotateVector g Y x,x⟫_ℝ = 0 := by
  let G := Unitary.linearIsometryEquiv g
  have he := G.inner_map_map (G.symm (Y (G x))) x
  rw [G.apply_symm_apply] at he
  change ⟪Y ((g : End n) x),(g : End n) x⟫_ℝ = _ at he
  exact he.symm.trans (hTan _ (by rwa [Unitary.norm_map]))

/-- The genuine Levi-Civita derivative commutes with the pullback. -/
theorem covD_rotateVector (g : TensorRotationGroup n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    covD (rotateVector g Y) x = rotateTensor g (covD Y) x := by
  apply ContinuousLinearMap.ext
  intro u
  unfold covD
  rw [fderiv_rotateVector g hY]
  let G := Unitary.linearIsometryEquiv g
  change proj x (G.symm (fderiv ℝ Y (G x) (G (proj x u)))) =
    G.symm (proj (G x) (fderiv ℝ Y (G x) (proj (G x) (G u))))
  have h1 : proj (G x) (G u) = G (proj x u) := proj_rotate g x u
  rw [h1]
  let w := fderiv ℝ Y (G x) (G (proj x u))
  have h2 := proj_rotate (star g) (G x) w
  change proj (G.symm (G x)) (G.symm w) = G.symm (proj (G x) w) at h2
  rwa [G.symm_apply_apply] at h2

theorem stressDivTest_rotate (g : TensorRotationGroup n) (V : Amb n → End n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    stressDivTest (rotateTensor g V) (rotateVector g Y) x =
      stressDivTest V Y ((g : End n) x) := by
  unfold stressDivTest
  have h : (rotateTensor g V x).comp (fderiv ℝ (rotateVector g Y) x) =
      rotateTensor g (fun y => (V y).comp (fderiv ℝ Y y)) x := by
    rw [fderiv_rotateVector g hY]
    apply ContinuousLinearMap.ext
    intro u
    simp only [rotateTensor_apply, ContinuousLinearMap.comp_apply]
    let G := Unitary.linearIsometryEquiv g
    change G.symm (V (G x) (G (G.symm (fderiv ℝ Y (G x) (G u))))) =
      G.symm (V (G x) (fderiv ℝ Y (G x) (G u)))
    rw [G.apply_symm_apply]
  change LinearMap.trace ℝ (Amb n) ((rotateTensor g V x).comp (fderiv ℝ (rotateVector g Y) x)).toLinearMap = _
  rw [h, rotateTensor_trace]

theorem measurePreserving_unitary_round (g : TensorRotationGroup n) :
    MeasurePreserving (fun x : Amb n => (g : End n) x) (round n) (round n) := by
  let G := Unitary.linearIsometryEquiv g
  have h := Smoothing.round_invariant (Smoothing.liftIso G)
  have he : Smoothing.op (Smoothing.liftIso G) = fun x : Amb n => (g : End n) x :=
    funext (Smoothing.liftIso_apply G)
  rwa [he] at h

end YauGap.Geometry
