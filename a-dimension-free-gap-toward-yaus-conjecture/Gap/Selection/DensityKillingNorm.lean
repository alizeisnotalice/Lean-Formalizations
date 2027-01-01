module

public import Gap.Selection.FirstVariationRotation

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- Radius normalization makes the Killing direction a contraction when the
vector at its base point is tangential. -/
theorem densityKilling_norm_le (hn : 0 < n) {x v y : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (hv : ⟪v,x⟫_ℝ = 0) :
    ‖densityKilling x v y‖ ≤ ‖v‖ := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := ⟪x,y⟫_ℝ
  let d := ⟪v,y⟫_ℝ
  have hxx : ‖x‖^2 = (n : ℝ) := by rw [hx,Real.sq_sqrt hn₀.le]
  have hyy : ‖y‖^2 = (n : ℝ) := by rw [hy,Real.sq_sqrt hn₀.le]
  have hvx : ⟪x,v⟫_ℝ = 0 := (real_inner_comm v x).trans hv
  have hP : ‖proj x y‖^2 = (n : ℝ) - c^2/(n : ℝ) := by
    rw [proj_apply, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le), norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_smul_right,real_inner_comm x y]
    change ‖y‖^2 - 2*((n : ℝ)⁻¹*(c*c)) + ((n : ℝ)⁻¹*(|c| * ‖x‖))^2 = _
    rw [mul_pow,mul_pow,sq_abs,hxx,hyy]
    field_simp <;> ring
  have hvP : ⟪v,proj x y⟫_ℝ = d := by
    rw [proj_apply,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hv,mul_zero,mul_zero,sub_zero]
  have hD : d^2 ≤ ‖v‖^2 * ((n : ℝ) - c^2/(n : ℝ)) := by
    have h := abs_real_inner_le_norm v (proj x y)
    rw [hvP] at h
    have h' := (sq_le_sq₀ (abs_nonneg d) (mul_nonneg (norm_nonneg v) (norm_nonneg _))).mpr h
    rw [sq_abs,mul_pow,hP] at h'
    exact h'
  have he : (n : ℝ)*‖densityKilling x v y‖^2 =
      c^2/(n : ℝ)*‖v‖^2 + d^2 := by
    change (n : ℝ)*‖(n : ℝ)⁻¹ • planeKilling x v y‖^2 = _
    rw [planeKilling_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le),mul_pow,
      norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      real_inner_smul_left,real_inner_smul_right,hv,mul_zero,mul_zero,mul_zero,sub_zero,
      mul_pow,mul_pow,sq_abs,sq_abs,hxx]
    change (n : ℝ)*(((n:ℝ)⁻¹)^2*(c^2*‖v‖^2+d^2*(n:ℝ))) = _
    field_simp <;> ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply le_of_mul_le_mul_left _ hn₀
  rw [he]
  linarith only [hD,show ((n : ℝ)-c^2/(n : ℝ))*‖v‖^2 =
    (n : ℝ)*‖v‖^2-c^2/(n : ℝ)*‖v‖^2 by ring]

/-- Adjoint of the evaluation of the normalized Killing field at a point. -/
def densityKillingAdjoint (x y f : Amb n) : Amb n :=
  (n : ℝ)⁻¹ • (⟪x,y⟫_ℝ • f - ⟪f,x⟫_ℝ • y)

theorem densityKillingAdjoint_pairing (x y f v : Amb n) :
    ⟪densityKillingAdjoint x y f,v⟫_ℝ = ⟪f,densityKilling x v y⟫_ℝ := by
  change ⟪(n : ℝ)⁻¹ • (⟪x,y⟫_ℝ • f-⟪f,x⟫_ℝ • y),v⟫_ℝ =
    ⟪f,(n : ℝ)⁻¹ • planeKilling x v y⟫_ℝ
  rw [planeKilling_apply,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm y v]
  ring

theorem densityKillingAdjoint_tangent (x y f : Amb n) :
    ⟪densityKillingAdjoint x y f,x⟫_ℝ = 0 := by
  have h : densityKilling x x y = 0 := by
    change (n : ℝ)⁻¹ • planeKilling x x y = 0
    rw [planeKilling_apply,sub_self,smul_zero]
  rw [densityKillingAdjoint_pairing,h,inner_zero_right]

theorem densityKillingAdjoint_norm_le (hn : 0 < n) {x y : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) (f : Amb n) :
    ‖densityKillingAdjoint x y f‖ ≤ ‖f‖ := by
  let v := densityKillingAdjoint x y f
  by_cases hv : v = 0
  · rw [show densityKillingAdjoint x y f = 0 from hv,norm_zero]
    exact norm_nonneg _
  have hL := densityKilling_norm_le hn hx hy (densityKillingAdjoint_tangent x y f)
  have h : ‖v‖^2 ≤ ‖f‖*‖v‖ := by
    rw [← real_inner_self_eq_norm_sq,densityKillingAdjoint_pairing]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  change ‖v‖ ≤ ‖f‖
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  exact (pow_two ‖v‖).symm.trans_le h

end YauGap.Selection
