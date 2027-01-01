module
public import Gap.Core.Transfer.Rotation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Vanishing of the physical derivative on the zero set of a nonnegative weight -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem grad_zero (hn : 0 < n) (hw : ContDiff ℝ ∞ w)
    (hp : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ w y) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hz : w x = 0) : gradS w x = 0 := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let y := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hx,inv_mul_cancel₀ hr.ne']
  have hy₀ : y ≠ 0 := by intro hy0; simp [hy0] at hy
  have hyx : r • y = x := smul_inv_smul₀ hr.ne' x
  let W := fun z : Amb n => w (r • z)
  have hm : IsLocalMin (W ∘ radialRetraction) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({0} : Set (Amb n))ᶜ from hy₀)]
      with z hz'
    change w (r • radialRetraction y) ≤ w (r • radialRetraction z)
    rw [radialRetraction_eq_self_of_norm_eq_one hy,hyx,hz]
    apply hp
    rw [norm_smul,Real.norm_of_nonneg hr.le,Hodge.norm_radialRetraction hz',mul_one]
  have hR := (contDiffAt_radialRetraction (k := 1) hy₀).differentiableAt_one
  have hD : DifferentiableAt ℝ W (radialRetraction y) :=
    (hw.comp (contDiff_id.const_smul r)).differentiable (by simp) _
  have he := hm.fderiv_eq_zero
  rw [fderiv_comp y hD hR,radialRetraction_eq_self_of_norm_eq_one hy] at he
  have hR' : fderiv ℝ radialRetraction y = proj x := by
    rw [← hyx,proj_scale_eq_unit hn]
    ext1 v
    rw [fderiv_radialRetraction_eq_roundProjection hy,roundProjection,
      Hodge.sphereTangentProjection_apply,real_inner_comm]
  rw [hR',show W = (fun z => w (r • z)) from rfl,fderiv_comp_smul,hyx] at he
  apply ext_inner_right ℝ
  intro v
  rw [gradS,proj_inner_swap,inner_gradient_left,inner_zero_left]
  apply (mul_eq_zero.mp (show r * fderiv ℝ w x (proj x v) = 0 from
    DFunLike.congr_fun he v)).resolve_left hr.ne'

end YauGap.Transfer
