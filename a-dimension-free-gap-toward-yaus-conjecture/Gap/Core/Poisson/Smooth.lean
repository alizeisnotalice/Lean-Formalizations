module
public import Gap.Core.Poisson.Rotations

/-! # Smooth representatives for all bounded rotation-equivariant operators on C(S) -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

variable (T : UnitValues n →L[ℝ] UnitValues n)
  (hT : ∀ (e : Amb n ≃ₗᵢ[ℝ] Amb n) (g : UnitValues n),
    T (precompUnitIso e g) = precompUnitIso e (T g))

include hT in
theorem smooth_radial {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => T (roundRestrict f hf.continuous) (unitRadialSite y)) x := by
  let q := unitRadialSite x
  let R (y : Amb n) := q.val + radialRetraction y
  have hq : ‖q.val‖ = 1 := by simp
  have hR : R x ≠ 0 := by
    change q.val + radialRetraction x ≠ 0
    rw [← unitRadialSite_ne_zero hx]
    intro he
    have hz : (2:ℝ) • q.val = 0 := by rw [two_smul]; exact he
    have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num : (2:ℝ) ≠ 0)
    simp [h0] at hq
  have hc : ContinuousAt R x :=
    continuousAt_const.add (contDiffAt_radialRetraction (k := ∞) hx).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ R y ≠ 0 :=
    (isOpen_compl_singleton.eventually_mem hx).and
      (hc.eventually (isOpen_compl_singleton.eventually_mem hR))
  let ev : UnitValues n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
  have he : ContDiffAt ℝ ∞ (fun y => T (rotatedUniformData hf.continuous q y) q) x :=
    (ev.comp T).contDiff.contDiffAt.comp x (contDiffAt_rotatedUniformData hf q hx hR)
  apply he.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hm : unitSiteRotate (siteReflection (R y)) q = unitRadialSite y := by
    apply Subtype.ext
    change siteReflection (q.val + radialRetraction y) q.val = (unitRadialSite y).val
    rw [unitRadialSite_ne_zero hy.1]
    exact siteReflection_moves_unit hq (norm_radialRetraction hy.1) hy.2
  rw [rotatedUniformData_eq,hT,← hm]
  rfl

include hT in
theorem smooth_image {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u : SmoothSphereTests n, smoothUnitRestrict n u = T (roundRestrict f hf.continuous) := by
  let u := T (roundRestrict f hf.continuous)
  let W := fun y => u (unitRadialSite y)
  let χ (y : Amb n) := Real.smoothTransition (2*‖y‖^2-1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))).sub contDiff_const)
  let F (y : Amb n) := χ y * W y
  have hc : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases hy : y = 0
    · subst y
      apply (show ContDiffAt ℝ ∞ (fun _ : Amb n => (0:ℝ)) 0 from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:Amb n) (by norm_num : (0:ℝ) < 1/2)] with z hz
      have hz' : ‖z‖ < 1/2 := by simpa [mem_ball,dist_zero_right] using hz
      have he : χ z = 0 := Real.smoothTransition.zero_of_nonpos
        (by nlinarith only [hz',norm_nonneg z,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz'.le)])
      exact mul_eq_zero_of_left he _
    · exact hχ.contDiffAt.mul (smooth_radial T hT hf hy)
  refine ⟨⟨F,hc⟩,?_⟩
  ext q
  change χ q.val * u (unitRadialSite q.val) = u q
  have he : χ q.val = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [show ‖q.val‖ = 1 by simp]; norm_num)
  rw [he,unitRadialSite_on_unit,one_mul]

end YauGap.Poisson
