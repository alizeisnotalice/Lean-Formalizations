module

public import Gap.Moving.SobolevOperators
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

variable {n : ℕ}

def unitProj (x : Amb n) : End n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x

def unitGrad (f : Amb n → ℝ) (x : Amb n) : Amb n :=
  unitProj x (gradient f x)

def unitHess (f : Amb n → ℝ) (x : Amb n) : End n :=
  (unitProj x).comp ((fderiv ℝ (unitGrad f) x).comp (unitProj x))

def unitDivergence (Y : Amb n → Amb n) (x : Amb n) : ℝ :=
  traceFiber n (fderiv ℝ Y x) - ⟪fderiv ℝ Y x x, x⟫_ℝ

theorem unitProj_apply (x v : Amb n) : unitProj x v = v - ⟪x, v⟫_ℝ • x := rfl

theorem proj_sqrt_smul (hn : 0 < n) (x : Amb n) :
    proj (Real.sqrt n • x) = unitProj x := by
  apply ContinuousLinearMap.ext
  intro z
  rw [proj_apply, unitProj_apply, real_inner_smul_left]
  congr 1
  rw [smul_smul, smul_smul]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  calc
    (n : ℝ)⁻¹ * (Real.sqrt n * ⟪x, z⟫_ℝ) * Real.sqrt n =
        (n : ℝ)⁻¹ * (Real.sqrt n)^2 * ⟪x, z⟫_ℝ := by ring
    _ = _ := by rw [hs, inv_mul_cancel₀ hn', one_mul]

theorem unitGrad_dilation (hn : 0 < n) (f : Amb n → ℝ) :
    unitGrad (fun y => f (Real.sqrt n • y)) =
      fun x => Real.sqrt n • gradS f (Real.sqrt n • x) := by
  funext x
  have hgrad : gradient (fun y => f (Real.sqrt n • y)) x =
      Real.sqrt n • gradient f (Real.sqrt n • x) := by
    simp only [gradient, fderiv_comp_smul, map_smul]
  rw [unitGrad, hgrad, map_smul, ← proj_sqrt_smul hn, gradS]

theorem unitHess_dilation (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Amb n) : unitHess (fun y => f (Real.sqrt n • y)) x =
      (n : ℝ) • hessS f (Real.sqrt n • x) := by
  have hscale : DifferentiableAt ℝ (fun y : Amb n => Real.sqrt n • y) x :=
    (Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).differentiableAt
  have hd : DifferentiableAt ℝ (fun y => gradS f (Real.sqrt n • y)) x :=
    ((contDiff_roundGrad hf).differentiable (by simp) _).comp x hscale
  have hderiv : fderiv ℝ (fun y => Real.sqrt n • gradS f (Real.sqrt n • y)) x =
      (n : ℝ) • fderiv ℝ (gradS f) (Real.sqrt n • x) := by
    rw [show (fun y => Real.sqrt n • gradS f (Real.sqrt n • y)) =
      Real.sqrt n • (fun y => gradS f (Real.sqrt n • y)) by rfl,
      fderiv_const_smul hd, fderiv_comp_smul, smul_smul, ← pow_two,
      Real.sq_sqrt (by positivity)]
  unfold unitHess hessS covD
  rw [unitGrad_dilation hn, hderiv, proj_sqrt_smul hn]
  apply ContinuousLinearMap.ext
  intro z
  change unitProj x ((n : ℝ) • fderiv ℝ (gradS f) (Real.sqrt n • x) (unitProj x z)) =
    (n : ℝ) • unitProj x (fderiv ℝ (gradS f) (Real.sqrt n • x) (unitProj x z))
  exact map_smul _ _ _

theorem unitProj_idempotent {x : Amb n} (hx : ‖x‖ = 1) :
    (unitProj x).comp (unitProj x) = unitProj x := by
  have hunit : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  apply ContinuousLinearMap.ext
  intro z
  change unitProj x (unitProj x z) = unitProj x z
  conv_lhs => rw [unitProj_apply]
  rw [unitProj_apply x z, inner_sub_right, real_inner_smul_right, hunit, mul_one, sub_self,
    zero_smul, sub_zero]

theorem trace_unitProj_comp_unitProj {x : Amb n} (hx : ‖x‖ = 1) (D : End n) :
    traceFiber n ((unitProj x).comp (D.comp (unitProj x))) =
      traceFiber n D - ⟪D x, x⟫_ℝ := by
  change LinearMap.trace ℝ (Amb n) ((unitProj x).comp (D.comp (unitProj x))).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc, unitProj_idempotent hx]
  have hD : D.comp (unitProj x) = D - (innerSL ℝ x).smulRight (D x) := by
    apply ContinuousLinearMap.ext
    intro z
    change D (unitProj x z) = D z - ⟪x, z⟫_ℝ • D x
    rw [unitProj_apply, map_sub, map_smul]
  rw [hD]
  change LinearMap.trace ℝ (Amb n) (D.toLinearMap -
    (innerSL ℝ x).toLinearMap.smulRight (D x)) = _
  rw [map_sub, LinearMap.trace_smulRight]
  change traceFiber n D - ⟪x, D x⟫_ℝ = _
  rw [real_inner_comm x (D x)]

/-- Exact scale conversion of the actual scalar Laplacian at the unit sphere. -/
theorem unitLap_dilation (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = 1) :
    unitDivergence (unitGrad (fun y => f (Real.sqrt n • y))) x =
      n * lapS f (Real.sqrt n • x) := by
  calc
    _ = traceFiber n (unitHess (fun y => f (Real.sqrt n • y)) x) :=
      (trace_unitProj_comp_unitProj hx _).symm
    _ = _ := by rw [unitHess_dilation hn hf, map_smul]; rfl

end YauGap.Moving
