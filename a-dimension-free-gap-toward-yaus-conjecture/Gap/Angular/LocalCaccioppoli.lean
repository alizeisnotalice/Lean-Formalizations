module

public import Gap.Angular.DyadicMasks
public import Gap.Geometry.RoundGreen

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem gradS_product_apply {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Amb n) : gradS (f*g) x = g x • gradS f x + f x • gradS g x := by
  unfold gradS
  rw [gradient, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [map_add,map_smul]
  simp only [gradient]
  exact add_comm _ _

/-- The energy estimate obtained by a genuine spherical integration by
parts with the product test (feta^2). -/
theorem round_local_caccioppoli (hn : 0 < n)
    {f η : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) :
    (∫ x, (η x)^2*‖gradS f x‖^2 ∂round n) ≤
      2*(∫ x, (-lapS f x)*f x*(η x)^2 ∂round n) +
        4*(∫ x, (f x)^2*‖gradS η x‖^2 ∂round n) := by
  let g := f*(η*η)
  have hg : ContDiff ℝ ∞ g := hf.mul (hη.mul hη)
  have hGrad (x : Amb n) : gradS g x = (η x)^2 • gradS f x + (2*f x*η x) • gradS η x := by
    change gradS (f*(fun y ↦ η y*η y)) x = _
    have hEta := gradS_product_apply hη hη x
    change gradS (fun y ↦ η y*η y) x = _ at hEta
    rw [gradS_product_apply hf (hη.mul hη) x,hEta]
    simp only [smul_add,smul_smul]
    module
  let R := round n
  let J x := (η x)^2*‖gradS f x‖^2
  let H x := ⟪gradS f x,gradS g x⟫_ℝ
  let E x := (f x)^2*‖gradS η x‖^2
  have hPoint (x : Amb n) : (1/2)*J x ≤ H x+2*E x := by
    have hNorm := sq_nonneg ‖η x • gradS f x + (2*f x) • gradS η x‖
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right] at hNorm
    simp only [J,H,E,hGrad,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith only [hNorm]
  have hS := isotropic_round_stress hn
  have hJI : Integrable J R := hS.integrable ((hη.continuous.pow 2).mul ((contDiff_gradS hf).continuous.norm.pow 2))
  have hHI : Integrable H R := hS.integrable ((contDiff_gradS hf).continuous.inner (contDiff_gradS hg).continuous)
  have hEI : Integrable E R := hS.integrable ((hf.continuous.pow 2).mul ((contDiff_gradS hη).continuous.norm.pow 2))
  have hI := integral_mono (hJI.const_mul (1/2)) (hHI.add (hEI.const_mul 2)) hPoint
  change (∫ x, (1/2)*J x ∂R) ≤ ∫ x, H x+2*E x ∂R at hI
  rw [integral_const_mul,integral_add hHI (hEI.const_mul 2),integral_const_mul] at hI
  have hGreen : (∫ x, H x ∂R) = ∫ x, (-lapS f x)*f x*(η x)^2 ∂R := by
    change (∫ x, ⟪gradS f x,gradS g x⟫_ℝ ∂R) = _
    rw [round_green hn hf hg,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun x ↦ by simp only [g,Pi.mul_apply]; ring)
  rw [hGreen] at hI
  change (∫ x, J x ∂R) ≤ _+4*(∫ x, E x ∂R)
  linarith only [hI]

end YauGap.Geometry
