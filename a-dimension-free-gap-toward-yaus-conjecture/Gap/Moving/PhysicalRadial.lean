module

public import Gap.Moving.BochnerBridge
public import Gap.Geometry.RoundBochnerScale

@[expose] public noncomputable section

open InnerProductSpace Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Hodge

variable {n : ℕ}

/-- The radial retraction onto the actual radius-(sqrt n) sphere. -/
def physicalRadial (n : ℕ) (x : Amb n) : Amb n :=
  Real.sqrt n • radialRetraction x

theorem physicalRadial_norm {x : Amb n} (hx : x ≠ 0) :
    ‖physicalRadial n x‖ = Real.sqrt n := by
  rw [physicalRadial,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),norm_radialRetraction hx,mul_one]

theorem physicalRadial_eq_self {x : Amb n} (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) :
    physicalRadial n x = x := by
  rw [physicalRadial,radialRetraction,hx,smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne',one_smul]

theorem physicalRadial_contDiffAt {x : Amb n} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (physicalRadial n) x :=
  (contDiffAt_radialRetraction (k := 1) hx).const_smul _

theorem physicalRadial_fderiv_on_sphere {x : Amb n} (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) :
    fderiv ℝ (physicalRadial n) x = proj x := by
  let r := Real.sqrt (n:ℝ)
  let Q := (r⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hQ : Q x = r⁻¹ • x := rfl
  have hunit : ‖Q x‖ = 1 := by
    rw [hQ,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hx,inv_mul_cancel₀ hr.ne']
  have hQ₀ : Q x ≠ 0 := by intro he; rw [he,norm_zero] at hunit; norm_num at hunit
  have hR : physicalRadial n = fun y => r • radialRetraction (Q y) := by
    funext y
    change r • radialRetraction y = r • radialRetraction (r⁻¹ • y)
    rw [radialRetraction_smul_pos (inv_pos.mpr hr)]
  have hD := (((contDiffAt_radialRetraction (k := 1) hQ₀).differentiableAt_one.hasFDerivAt.comp x
    Q.hasFDerivAt).const_smul r).fderiv
  change fderiv ℝ (fun y => r • radialRetraction (Q y)) x = _ at hD
  rw [hR,hD]
  apply ContinuousLinearMap.ext
  intro z
  change r • fderiv ℝ radialRetraction (Q x) (r⁻¹ • z) = proj x z
  rw [map_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,
    fderiv_radialRetraction_eq_roundProjection hunit,← unitProj_eq_roundProjection]
  have he : x = r • (Q x) := by rw [hQ,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have heP : proj x = unitProj (Q x) := by
    conv_lhs => rw [he]
    exact proj_scale_eq_unit hn _
  rw [heP]

/-- Away from the origin every variation of the radial retraction is
tangent at its actual landing point. -/
theorem physicalRadial_fderiv_tangent {x : Amb n} (hx : x ≠ 0) (u : Amb n) :
    ⟪physicalRadial n x, fderiv ℝ (physicalRadial n) x u⟫_ℝ = 0 := by
  let R := physicalRadial n
  have hD := ((hasStrictFDerivAt_norm_sq (R x)).hasFDerivAt.comp x
    (physicalRadial_contDiffAt hx).differentiableAt_one.hasFDerivAt).fderiv
  have he : (fun y : Amb n => ‖R y‖^2) =ᶠ[𝓝 x] (fun _ => (Real.sqrt (n:ℝ))^2) := by
    have ho : IsOpen ({(0 : Amb n)}ᶜ : Set (Amb n)) := isClosed_singleton.isOpen_compl
    filter_upwards [ho.mem_nhds (show x ∈ ({(0 : Amb n)}ᶜ : Set (Amb n)) from hx)] with y hy
    rw [show ‖R y‖ = Real.sqrt n from physicalRadial_norm hy]
  have hE : fderiv ℝ (fun y : Amb n => ‖R y‖^2) x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  change fderiv ℝ (fun y : Amb n => ‖R y‖^2) x = _ at hD
  have h := congrArg (fun T : Amb n →L[ℝ] ℝ => T u) (hD.symm.trans hE)
  simp only [ContinuousLinearMap.comp_apply,two_smul] at h
  change ⟪R x,fderiv ℝ R x u⟫_ℝ + ⟪R x,fderiv ℝ R x u⟫_ℝ = 0 at h
  linarith only [h]

end YauGap.Moving
