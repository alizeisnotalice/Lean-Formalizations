module

public import Gap.Selection.ContinuousSuperposition
public import Gap.Selection.SphericalSiteIsometry
public import Gap.Selection.UniformSphericalRotations
public import Gap.Selection.UniformPotentialSmooth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

/-- Radial projection to the true unit sphere, assigned a value at zero. -/
def unitRadialSite (x : Amb n) : RoundSphere n := by
  classical
  exact if hx : x ≠ 0 then
    ⟨radialRetraction x, mem_sphere_zero_iff_norm.mpr (norm_radialRetraction hx)⟩
  else unitBasePoint n

theorem unitRadialSite_ne_zero {x : Amb n} (hx : x ≠ 0) :
    (unitRadialSite x).val = radialRetraction x := by
  classical
  simp [unitRadialSite,hx]

theorem unitRadialSite_on_unit (q : RoundSphere n) : unitRadialSite q.val = q := by
  have hq : ‖q.val‖ = 1 := by simp
  have hq₀ : q.val ≠ 0 := by intro he; simp [he] at hq
  apply Subtype.ext
  rw [unitRadialSite_ne_zero hq₀, radialRetraction_eq_self_of_norm_eq_one hq]

def rotatedUniformData {F : Amb n → ℝ} (hF : Continuous F) (q : RoundSphere n) (x : Amb n) :
    UnitValues n :=
  continuousSuperposition hF (unitEndEvaluator n (siteReflectionMap (q.val + radialRetraction x)))

theorem rotatedUniformData_eq {F : Amb n → ℝ} (hF : Continuous F) (q : RoundSphere n)
    (x : Amb n) :
    rotatedUniformData hF q x =
      precompUnitIso (siteReflection (q.val + radialRetraction x)) (roundRestrict F hF) := rfl

theorem contDiffAt_rotatedUniformData {F : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (q : RoundSphere n) {x : Amb n} (hx : x ≠ 0)
    (hq : q.val + radialRetraction x ≠ 0) :
    ContDiffAt ℝ ∞ (rotatedUniformData hF.continuous q) x := by
  have hS : ContDiffAt ℝ ∞ (fun y : Amb n => q.val + radialRetraction y) x :=
    contDiffAt_const.add (contDiffAt_radialRetraction hx)
  have hM := (contDiffAt_siteReflectionMap hq).comp x hS
  exact (contDiff_continuousSuperposition hF).contDiffAt.comp x
    ((unitEndEvaluator n).contDiff.contDiffAt.comp x hM)

/-- The radial representative of the uniform potential resolvent is smooth
at each nonzero ambient point by smooth variation of orthogonal coordinates. -/
theorem contDiffAt_uniformPotential_radial {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {ρ g : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ q : RoundSphere n, 0 < ρ q.val ∧ ρ q.val ≤ a) {x : Amb n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => uniformPotentialResolvent a b
      (roundRestrict ρ hρ.continuous) (roundRestrict g hg.continuous) (unitRadialSite y)) x := by
  let q := unitRadialSite x
  let U := uniformPotentialResolvent a b (roundRestrict ρ hρ.continuous) (roundRestrict g hg.continuous)
  let R (y : Amb n) := q.val + radialRetraction y
  have hq : ‖q.val‖ = 1 := by simp
  have hR : R x ≠ 0 := by
    change q.val + radialRetraction x ≠ 0
    rw [← unitRadialSite_ne_zero hx]
    intro h
    have hh : (2 : ℝ) • q.val = 0 := by rw [two_smul]; exact h
    have he := (smul_eq_zero.mp hh).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
    simp [he] at hq
  have hcontR : ContinuousAt R x :=
    continuousAt_const.add (contDiffAt_radialRetraction (k := ∞) hx).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ R y ≠ 0 :=
    (isOpen_compl_singleton.eventually_mem hx).and
      (hcontR.eventually (isOpen_compl_singleton.eventually_mem hR))
  let F (y : Amb n) := uniformPotentialResolvent a b (rotatedUniformData hρ.continuous q y)
    (rotatedUniformData hg.continuous q y)
  have hF : ContDiffAt ℝ ∞ F x := by
    apply contDiffAt_uniformPotentialResolvent ha hb
      (contDiffAt_rotatedUniformData hρ q hx hR) (contDiffAt_rotatedUniformData hg q hx hR)
    intro z
    rw [rotatedUniformData_eq]
    exact hpos (unitSiteRotate (siteReflection (R x)) z)
  let Ev : UnitValues n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
  have hEval : ContDiffAt ℝ ∞ (fun y => F y q) x := by
    change ContDiffAt ℝ ∞ (Ev ∘ F) x
    exact (ContinuousLinearMap.contDiff (E := UnitValues n) (F := ℝ) Ev).contDiffAt.comp x hF
  apply hEval.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hMove : unitSiteRotate (siteReflection (R y)) q = unitRadialSite y := by
    apply Subtype.ext
    change siteReflection (q.val + radialRetraction y) q.val = (unitRadialSite y).val
    rw [unitRadialSite_ne_zero hy.1]
    exact siteReflection_moves_unit hq (norm_radialRetraction hy.1) hy.2
  change U (unitRadialSite y) = F y q
  have he : F y = precompUnitIso (siteReflection (R y)) U := by
    unfold F U
    rw [rotatedUniformData_eq,rotatedUniformData_eq]
    exact uniformPotentialResolvent_precomp ha hb _ _ _ hpos
  rw [he]
  change U (unitRadialSite y) = U (unitSiteRotate (siteReflection (R y)) q)
  rw [hMove]

/-- With smooth ambient coefficients and forcing, the actual uniform
resolvent has a globally smooth ambient representative. -/
theorem exists_smooth_uniformPotential {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {ρ g : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ q : RoundSphere n, 0 < ρ q.val ∧ ρ q.val ≤ a) :
    ∃ f : SmoothSphereTests n, smoothUnitRestrict n f =
      uniformPotentialResolvent a b (roundRestrict ρ hρ.continuous) (roundRestrict g hg.continuous) := by
  let U := uniformPotentialResolvent a b (roundRestrict ρ hρ.continuous) (roundRestrict g hg.continuous)
  let W (x : Amb n) := U (unitRadialSite x)
  let χ (x : Amb n) := Real.smoothTransition (2*‖x‖^2-1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))).sub contDiff_const)
  let F (x : Amb n) := χ x * W x
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x = 0
    · subst x
      apply (show ContDiffAt ℝ ∞ (fun _ : Amb n => (0 : ℝ)) 0 from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Amb n) (by norm_num : (0 : ℝ) < 1/2)]
        with y hy
      have hyr : ‖y‖ < 1/2 := by simpa only [mem_ball,dist_zero_right] using hy
      have hyχ : χ y = 0 := Real.smoothTransition.zero_of_nonpos
        (by nlinarith only [hyr, norm_nonneg y, sq_nonneg (‖y‖ - 1/2), mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hyr.le)])
      change χ y * W y = 0
      rw [hyχ, zero_mul]
    · exact hχ.contDiffAt.mul (contDiffAt_uniformPotential_radial ha hb hρ hg hpos hx)
  refine ⟨⟨F,hF⟩, ?_⟩
  ext q
  change χ q.val * U (unitRadialSite q.val) = U q
  have hχone : χ q.val = 1 := Real.smoothTransition.one_of_one_le
    (by rw [show ‖q.val‖ = 1 by simp]; norm_num)
  rw [hχone,unitRadialSite_on_unit,one_mul]

end YauGap.Selection
