module

public import Gap.Core.Stress
public import Gap.Geometry.ProjectionFacts
public import YauGap.Green.Spectrum
public import Mathlib.Tactic.Ring

/-! # First variation of a smooth embedded minimal hypersurface -/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

variable {n : ℕ} {M : Set (Amb n)}

private def ambientCoordinate (i : Fin (n + 2)) : Amb n →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ i)

private theorem gradient_coordinate (i : Fin (n + 2)) (x : Amb n) :
    gradient (ambientCoordinate i) x = EuclideanSpace.basisFun (Fin (n + 2)) ℝ i := by
  rw [gradient, ContinuousLinearMap.fderiv]
  exact (toDual ℝ (Amb n)).symm_apply_apply _

/-- On a minimal hypersurface, linear ambient functions have the eigenvalue (n). -/
theorem unit_laplacian_linear (hM : Hypersurface M) (L : Amb n →L[ℝ] ℝ) :
    Green.IsLaplacian M L (fun x => -((n : ℝ) * L x)) := by
  intro U X hPatch u hu
  obtain ⟨V, hV, himage⟩ := hPatch.2.2.2.2
  have hd : ContDiffAt ℝ 2 X u :=
    (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hu)).of_le (by simp)
  have hnear : ∀ᶠ y in 𝓝 u, y ∈ U := hPatch.1.mem_nhds hu
  have hunit : ∀ᶠ y in 𝓝 u, ‖X y‖ = 1 :=
    hnear.mono fun y hy =>
      hM.2.2.1 (X y) (by
        have hx : X y ∈ X '' U := ⟨y, hy, rfl⟩
        rw [himage] at hx
        exact hx.1)
  have hcurvature : sphericalMeanCurvature X u = 0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hPatch u hu
  change localLaplacian X (L ∘ X) u = _
  rw [localLaplacian_comp_linear hd L,
    (sphericalMeanCurvature_eq_zero_iff hd hunit (hPatch.2.2.1 u hu)).mp hcurvature,
    map_smul]
  ring

/-- The projection is continuous on the actual embedded image. -/
theorem continuousOn_surfaceTangent (hM : Hypersurface M) :
    ContinuousOn (surfaceTangent M) M := by
  classical
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hcol (i : Fin (n + 2)) :
      ContinuousOn (fun x => surfaceTangent M x (b i)) M := by
    have h := continuousOn_surfaceGradient hM.2.2.2.1
        ((ambientCoordinate i).contDiff : ContDiff ℝ 1 (ambientCoordinate i))
    refine h.congr ?_
    intro x hx
    simp only [surfaceGradient, gradient_coordinate, b]
  have hsum : (fun x : Amb n => ∑ i, (ambientCoordinate i).smulRight
      (surfaceTangent M x (b i))) = surfaceTangent M := by
    funext x
    ext1 z
    calc
      _ = ∑ i, (ambientCoordinate i) z • surfaceTangent M x (b i) :=
        map_sum (ContinuousLinearMap.apply ℝ (Amb n) z) _ _
      _ = surfaceTangent M x z := by
        simp_rw [← map_smul]
        rw [← map_sum]
        exact congrArg (surfaceTangent M x) (b.sum_repr' z)
  rw [← hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n) (ambientCoordinate i)).continuous.comp_continuousOn
      (hcol i))

theorem surfaceTangent_admissible_unit (hM : Hypersurface M) {x : Amb n} (hx : x ∈ M) :
    Admissible x (surfaceTangent M x) := by
  obtain ⟨U, X, hPatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  rw [surfaceTangent_eq_chart hPatch hu]
  let W := LinearMap.range (fderiv ℝ X u).toLinearMap
  have hd := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hu)).differentiableAt (by simp)
  have hnear : ∀ᶠ y in 𝓝 u, y ∈ U := hPatch.1.mem_nhds hu
  have hunit : ∀ᶠ y in 𝓝 u, ‖X y‖ = 1 :=
    hnear.mono fun y hy =>
      hM.2.2.1 (X y) (Area.patch_image_subset hPatch (Subset.refl U) ⟨y, hy, rfl⟩)
  refine ⟨tangentProjection_position_eq_zero hd hunit, ?_, ?_, ?_, ?_⟩
  · exact Submodule.inner_starProjection_left_eq_right W
  · exact inner_project_nonneg W
  · intro z
    rw [← real_inner_self_eq_norm_sq]
    exact inner_project_le W z
  · change LinearMap.trace ℝ (Amb n) W.starProjection.toLinearMap = _
    rw [trace_projection, LinearMap.finrank_range_of_inj (hPatch.2.2.1 u hu)]
    simp

/-- Contraction with the derivative expanded in the ambient coordinate basis. -/
private theorem unit_variation_integrand (hM : Hypersurface M) {x : Amb n} (hx : x ∈ M)
    {Y : Amb n → Amb n} (hY : DifferentiableAt ℝ Y x) :
    stressDivTest (surfaceTangent M) Y x =
      ∑ i, ⟪surfaceGradient M (ambientCoordinate i) x,
        surfaceGradient M (ambientCoordinate i ∘ Y) x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let P := surfaceTangent M x
  have hP := (surfaceTangent_admissible_unit hM hx).2.1
  have hPid : ∀ z, P (P z) = P z := by
    intro z
    obtain ⟨U, X, hPatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
    dsimp only [P]
    rw [surfaceTangent_eq_chart hPatch hu]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)
  unfold stressDivTest
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm', ← ContinuousLinearMap.toLinearMap_comp,
    trace_in_orthonormal_basis b]
  apply Finset.sum_congr rfl
  intro i hi
  rw [surfaceGradient, surfaceGradient, gradient_coordinate, ContinuousLinearMap.comp_apply]
  change ⟪b i, fderiv ℝ Y x (P (b i))⟫_ℝ =
    ⟪P (b i), P (gradient (ambientCoordinate i ∘ Y) x)⟫_ℝ
  rw [← hP, hPid, real_inner_comm (gradient (ambientCoordinate i ∘ Y) x) (P (b i)),
    inner_gradient_left, (ambientCoordinate i).fderiv_comp_left hY]
  rfl

/-- First variation on the unit sphere, including the radial term. -/
theorem unit_first_variation (hM : Hypersurface M)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    (∫ x, stressDivTest (surfaceTangent M) Y x ∂surfaceMeasure M) =
      (n : ℝ) * ∫ x, ⟪Y x, x⟫_ℝ ∂surfaceMeasure M := by
  classical
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hspan : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have hcomp (i : Fin (n + 2)) : ContDiff ℝ ∞ (ambientCoordinate i ∘ Y) :=
    (ambientCoordinate i).contDiff.comp hY
  have hchange := integral_congr_ae (hspan.mono fun x hx =>
    unit_variation_integrand hM hx (hY.differentiable (by simp) x))
  rw [hchange, integral_finsetSum _ (fun i _ =>
    integrable_surfaceGradient_inner hM ((ambientCoordinate i).contDiff)
      ((hcomp i).of_le (by simp)))]
  change (∑ i, dirichletForm M (ambientCoordinate i) (ambientCoordinate i ∘ Y)) = _
  have hweak (i : Fin (n + 2)) :
      dirichletForm M (ambientCoordinate i) (ambientCoordinate i ∘ Y) =
        (n : ℝ) * surfaceInner M (ambientCoordinate i) (ambientCoordinate i ∘ Y) :=
    Green.weak_of_eigenfunction hM (ambientCoordinate i).contDiff
      (unit_laplacian_linear hM (ambientCoordinate i)) _ (hcomp i)
  simp only [hweak, ← Finset.mul_sum, surfaceInner]
  rw [← integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (∑ i, ⟪b i, x⟫_ℝ * ⟪b i, Y x⟫_ℝ) = ⟪Y x, x⟫_ℝ
    rw [← real_inner_comm (Y x)]
    simpa only [real_inner_comm (b _) x] using b.sum_inner_mul_inner x (Y x)
  · intro i hi
    exact surface_integrable_of_continuousOn hM
      (((ambientCoordinate i).continuous.mul ((hcomp i).continuous)).continuousOn)

end YauGap.Geometry
