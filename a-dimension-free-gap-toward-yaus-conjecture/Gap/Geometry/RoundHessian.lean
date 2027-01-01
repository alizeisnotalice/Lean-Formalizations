module

public import Gap.Geometry.RoundGreen
public import YauGap.Hodge.Gradient

/-! # Hessian of a smooth ambient function restricted to the round sphere -/

@[expose] public noncomputable section

open InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem contDiff_gradient {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.contDiff.comp (hf.fderiv_right (by simp))

theorem proj_position_zero (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    proj x x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [proj_apply, real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity), smul_smul,
    inv_mul_cancel₀ hn0, one_smul, sub_self]

theorem hessS_apply (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (u : Amb n) :
    hessS f x u = proj x (fderiv ℝ (gradient f) x (proj x u)) -
      ((n : ℝ)⁻¹ * ⟪x, gradient f x⟫_ℝ) • proj x u := by
  let G := gradient f
  let R := fun z : Amb n => ⟪z, G z⟫_ℝ
  have hG := (contDiff_gradient hf).differentiable (by simp) x
  have hR := (differentiableAt_id.inner ℝ hG : DifferentiableAt ℝ R x)
  have hprod := hR.hasFDerivAt.smul (hasFDerivAt_id x)
  have hd := hG.hasFDerivAt.sub (hprod.const_smul (n : ℝ)⁻¹)
  change HasFDerivAt (gradS f) _ x at hd
  unfold hessS covD
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hd.fderiv]
  change proj x (fderiv ℝ G x (proj x u) - (n : ℝ)⁻¹ •
    (R x • proj x u + fderiv ℝ R x (proj x u) • x)) = _
  simp only [map_sub, map_smul, map_add, proj_position_zero hn hx, smul_zero,
    add_zero, proj_idempotent hn hx, smul_smul, R, G]

theorem hessS_symmetric (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (u v : Amb n) :
    ⟪hessS f x u, v⟫_ℝ = ⟪u, hessS f x v⟫_ℝ := by
  have h2 : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  rw [hessS_apply hn hx hf, hessS_apply hn hx hf, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, proj_inner_swap x u v,
    proj_inner_swap x (fderiv ℝ (gradient f) x (proj x u)) v,
    ← proj_inner_swap x u (fderiv ℝ (gradient f) x (proj x v)),
    real_inner_comm (fderiv ℝ (gradient f) x (proj x v)) (proj x u),
    inner_fderiv_gradient_eq_second h2, inner_fderiv_gradient_eq_second h2,
    h2.isSymmSndFDerivAt (by simp) (proj x u) (proj x v)]

end YauGap.Geometry
