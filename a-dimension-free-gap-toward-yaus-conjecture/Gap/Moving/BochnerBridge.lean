module

public import Gap.Moving.UnitSphere
public import YauGap.Hodge.GradientEnergy

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace MeasureTheory

namespace YauGap.Moving

open YauGap.Geometry YauGap.Hodge

variable {n : ℕ}

theorem unitProj_eq_roundProjection (x v : Amb n) :
    unitProj x v = roundProjection x v := by
  rw [unitProj_apply, roundProjection, real_inner_comm x v]

theorem unitGrad_eq_roundGradient (f : Amb n → ℝ) :
    unitGrad f = roundGradient f :=
  funext fun x => unitProj_eq_roundProjection x (gradient f x)

theorem unitDivergence_eq_sphereDivergence (Y : Amb n → Amb n) (x : Amb n) :
    unitDivergence Y x = sphereDivergence Y x := rfl

theorem unitHess_eq_covariantDerivative (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = 1) :
    unitHess f x = covariantDerivative (gradient f) x := by
  have hx₀ : x ≠ 0 := by intro he; simp [he] at hx
  have hR := (contDiffAt_radialRetraction (k := 1) hx₀).differentiableAt_one
  have hG : DifferentiableAt ℝ (unitGrad f) (radialRetraction x) := by
    rw [unitGrad_eq_roundGradient]
    change DifferentiableAt ℝ (sphereProjectedGradient f) (radialRetraction x)
    exact (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hradial : radialTangentField (gradient f) = unitGrad f ∘ radialRetraction := by
    funext y
    change roundProjection (radialRetraction y) (gradient f (radialRetraction y)) = _
    exact (unitProj_eq_roundProjection _ _).symm
  rw [covariantDerivative, hradial, fderiv_comp x hG hR, radialRetraction_eq_self_of_norm_eq_one hx]
  apply ContinuousLinearMap.ext
  intro y
  change unitProj x (fderiv ℝ (unitGrad f) x (unitProj x y)) =
    unitProj x (fderiv ℝ (unitGrad f) x (fderiv ℝ radialRetraction x y))
  rw [fderiv_radialRetraction_eq_roundProjection hx, unitProj_eq_roundProjection x y]

/-- Scalar unit-sphere Bochner identity for the actual projected derivatives. -/
theorem unit_bochner_identity {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x in sphere 0 1, tensorNormSquared (unitHess f x) ∂μHE[n + 1]) +
        (n : ℝ) * (∫ x in sphere 0 1, ‖unitGrad f x‖ ^ 2 ∂μHE[n + 1]) =
      ∫ x in sphere 0 1, (unitDivergence (unitGrad f) x)^2 ∂μHE[n + 1] := by
  have hgrad : ContDiff ℝ ∞ (gradient f) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_sphereGradient_of_contDiffAt hf.contDiffAt
  have hb := integrated_oneForm_bochner hgrad
  dsimp only at hb
  have hH :
      (∫ x in sphere (0 : Amb n) 1, covariantEnergy (gradient f) x ∂μHE[n + 1]) =
      ∫ x in sphere 0 1, tensorNormSquared (unitHess f x) ∂μHE[n + 1] := by
    apply setIntegral_congr_fun isClosed_sphere.measurableSet
    intro x hx
    change covariantEnergy (gradient f) x = tensorNormSquared (unitHess f x)
    rw [covariantEnergy, unitHess_eq_covariantDerivative f hf (by simpa using hx)]
  have hG :
      (∫ x in sphere (0 : Amb n) 1, ‖radialTangentField (gradient f) x‖^2 ∂μHE[n + 1]) =
      ∫ x in sphere 0 1, ‖unitGrad f x‖^2 ∂μHE[n + 1] := by
    apply setIntegral_congr_fun isClosed_sphere.measurableSet
    intro x hx
    have hx₁ : ‖x‖ = 1 := by simpa using hx
    change ‖radialTangentField (gradient f) x‖^2 = ‖unitGrad f x‖^2
    rw [radialTangentField, radialRetraction_eq_self_of_norm_eq_one hx₁, unitGrad,
      unitProj_eq_roundProjection]
  have hE :
      (∫ x in sphere (0 : Amb n) 1, exteriorEnergy (gradient f) x ∂μHE[n + 1]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      exteriorEnergy_gradient (hf.contDiffAt.of_le (by simp)) (by simpa using hx)
  have hL :
      (∫ x in sphere (0 : Amb n) 1,
        sphereDivergence (radialTangentField (gradient f)) x ^ 2 ∂μHE[n + 1]) =
      ∫ x in sphere 0 1, unitDivergence (unitGrad f) x ^ 2 ∂μHE[n + 1] := by
    apply setIntegral_congr_fun isClosed_sphere.measurableSet
    intro x hx
    change sphereDivergence (radialTangentField (gradient f)) x ^ 2 =
      unitDivergence (unitGrad f) x ^ 2
    rw [sphereDivergence_radialGradient hf (by simpa using hx), unitGrad_eq_roundGradient,
      unitDivergence_eq_sphereDivergence, roundLaplacian]
  rwa [hH, hG, hE, zero_add, hL] at hb

end YauGap.Moving
