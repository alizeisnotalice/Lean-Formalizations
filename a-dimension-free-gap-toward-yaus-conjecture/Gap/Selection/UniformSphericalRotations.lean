module

public import Gap.Selection.UniformPotentialResolvent

@[expose] public noncomputable section

open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

private theorem gradient_precomp_iso (e : Amb n ≃ₗᵢ[ℝ] Amb n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (q : Amb n) :
    gradient (f ∘ e) q = e.symm (gradient f (e q)) := by
  apply ext_inner_left ℝ
  intro v
  calc
    ⟪v,gradient (f ∘ e) q⟫_ℝ = fderiv ℝ (f ∘ e) q v := inner_gradient_right
    _ = fderiv ℝ f (e q) (e v) := by
      have h := (hf.differentiable (by simp) (e q)).hasFDerivAt.comp q
        e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      exact congrArg (fun L : Amb n →L[ℝ] ℝ => L v) h.fderiv
    _ = ⟪e v,gradient f (e q)⟫_ℝ := inner_gradient_right.symm
    _ = _ := by rw [← e.inner_map_map v (e.symm (gradient f (e q))),e.apply_symm_apply]

private theorem roundGradient_precomp_iso (e : Amb n ≃ₗᵢ[ℝ] Amb n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    roundGradient (f ∘ e) = fun q => e.symm (roundGradient f (e q)) := by
  funext q
  rw [roundGradient, gradient_precomp_iso e hf]
  change roundProjection q (e.symm (gradient f (e q))) =
    e.symm (roundProjection (e q) (gradient f (e q)))
  rw [roundProjection, roundProjection, map_sub, map_smul, e.symm_apply_apply,
    ← e.inner_map_map (e.symm (gradient f (e q))) q, e.apply_symm_apply]

/-- Scalar Laplacian equivariance on the literal round sphere. -/
theorem roundLaplacian_precomp_iso (e : Amb n ≃ₗᵢ[ℝ] Amb n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (q : Amb n) :
    roundLaplacian (f ∘ e) q = roundLaplacian f (e q) := by
  let E := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Ei := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ (roundGradient f) (e q)
  have hG : DifferentiableAt ℝ (roundGradient f) (e q) :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hD : fderiv ℝ (roundGradient (f ∘ e)) q = Ei.comp (D.comp E) := by
    rw [roundGradient_precomp_iso e hf]
    exact (Ei.hasFDerivAt.comp q (hG.hasFDerivAt.comp q E.hasFDerivAt)).fderiv
  rw [roundLaplacian, ← unitDivergence_eq_sphereDivergence, unitDivergence, hD]
  change traceFiber n (Ei.comp (D.comp E)) - ⟪e.symm (D (e q)), q⟫_ℝ =
    traceFiber n D - ⟪D (e q), e q⟫_ℝ
  rw [← e.inner_map_map (e.symm (D (e q))) q, e.apply_symm_apply]
  congr 1
  change LinearMap.trace ℝ (Amb n) ((Ei.comp (D.comp E)).toLinearMap) =
    LinearMap.trace ℝ (Amb n) D.toLinearMap
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro x
  change D (e (e.symm x)) = D x
  rw [e.apply_symm_apply]

/-- The action of a literal ambient orthogonal map on a spherical point. -/
def unitSiteRotate (e : Amb n ≃ₗᵢ[ℝ] Amb n) : C(RoundSphere n, RoundSphere n) :=
  let h (q : RoundSphere n) : e q.val ∈ RoundSphere n :=
    mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp q.property))
  ⟨fun q => ⟨e q.val, h q⟩, (e.continuous.comp continuous_subtypeVal).subtype_mk h⟩

def precompUnitIso (e : Amb n ≃ₗᵢ[ℝ] Amb n) : UnitValues n →L[ℝ] UnitValues n :=
  ContinuousMap.compCLM ℝ ℝ (unitSiteRotate e)

theorem precompUnitIso_mul (e : Amb n ≃ₗᵢ[ℝ] Amb n) (f g : UnitValues n) :
    precompUnitIso e (f*g) = precompUnitIso e f * precompUnitIso e g := rfl

theorem precompUnitIso_one (e : Amb n ≃ₗᵢ[ℝ] Amb n) :
    precompUnitIso e 1 = 1 := rfl

/-- Equality of the two C(S) operators follows from equality on the exact
smooth range of the shifted Laplacian. -/
theorem uniformRoundResolvent_precomp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (e : Amb n ≃ₗᵢ[ℝ] Amb n) (g : UnitValues n) :
    uniformRoundResolvent n a b (precompUnitIso e g) =
      precompUnitIso e (uniformRoundResolvent n a b g) := by
  let R := precompUnitIso e
  let K := uniformRoundResolvent n a b
  have hClosed : IsClosed {z | K (R z) = R (K z)} :=
    isClosed_eq (K.continuous.comp R.continuous) (R.continuous.comp K.continuous)
  exact (denseRange_shiftedUnitLoad ha hb).induction_on g hClosed (fun f => by
    let F : SmoothSphereTests n :=
      ⟨f.val ∘ e, (SmoothSphereTests.smooth f).comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff⟩
    have hR : R (shiftedUnitLoad a b f) = shiftedUnitLoad a b F := by
      ext x
      change shiftedUnitLoad a b f (unitSiteRotate e x) = shiftedUnitLoad a b F x
      rw [shiftedUnitLoad_apply, shiftedUnitLoad_apply]
      change a*f.val (e x.val) - b*roundLaplacian f.val (e x.val) =
        a*f.val (e x.val) - b*roundLaplacian (f.val ∘ e) x.val
      rw [roundLaplacian_precomp_iso e (SmoothSphereTests.smooth f) x.val]
    change K (R (shiftedUnitLoad a b f)) = R (K (shiftedUnitLoad a b f))
    rw [hR, show K (shiftedUnitLoad a b F) = smoothUnitRestrict n F from uniformRoundResolvent_load ha hb F,
      show K (shiftedUnitLoad a b f) = smoothUnitRestrict n f from uniformRoundResolvent_load ha hb f]
    ext x
    rfl)

theorem uniformPotentialResolvent_precomp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (e : Amb n ≃ₗᵢ[ℝ] Amb n) (σ g : UnitValues n) (hσ : ∀ q, 0 < σ q ∧ σ q ≤ a) :
    uniformPotentialResolvent a b (precompUnitIso e σ) (precompUnitIso e g) =
      precompUnitIso e (uniformPotentialResolvent a b σ g) := by
  let R := precompUnitIso e
  let u := uniformPotentialResolvent a b σ g
  have h := congrArg R (uniformPotentialResolvent_fixed ha hb σ hσ g)
  apply Eq.symm
  apply uniformPotentialResolvent_unique ha hb (R σ) (fun q => hσ (unitSiteRotate e q))
  change R u = uniformRoundResolvent n a b (R g + (a • 1 - R σ) * R u)
  have he : R (g + (a • 1 - σ) * u) = R g + (a • 1 - R σ) * R u := by
    simp only [R,map_add,map_sub,map_smul,precompUnitIso_mul,precompUnitIso_one]
  rw [← he, uniformRoundResolvent_precomp ha hb e]
  exact h

end YauGap.Selection
