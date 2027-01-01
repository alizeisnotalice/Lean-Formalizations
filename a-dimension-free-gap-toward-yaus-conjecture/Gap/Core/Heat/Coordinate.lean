module
public import Gap.Core.Heat.FiniteLimit
public import Gap.Geometry.RoundHessian
public import Gap.Core.Smoothing.Parameters

/-! # The shifted inner product on the actual scaled sphere -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Heat
open YauGap.Geometry
variable {n : ℕ} {x y : Amb n}

def axis (x : Amb n) : Amb n := (2 * (n:ℝ))⁻¹ • x

def coord (x y : Amb n) : ℝ := 1/2 + ⟪axis x,y⟫_ℝ

theorem coord_eq (x y : Amb n) : coord x y = 1/2 + ⟪x,y⟫_ℝ / (2*n) := by
  rw [coord,axis,real_inner_smul_left,div_eq_mul_inv,mul_comm _ ⟪x,y⟫_ℝ]
  ring

theorem coord_comm (x y : Amb n) : coord x y = coord y x := by
  rw [coord_eq,coord_eq,real_inner_comm]

theorem coord_smooth (x : Amb n) : ContDiff ℝ ∞ (coord x) :=
  contDiff_const.add ((innerSL ℝ (axis x)).contDiff)

theorem coord_pair_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Amb n × Amb n => coord p.1 p.2) :=
  contDiff_const.add (((contDiff_fst.const_smul (2*(n:ℝ))⁻¹).inner ℝ contDiff_snd))

theorem coord_range (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) :
    0 ≤ coord x y ∧ coord x y ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy,← sq,Real.sq_sqrt (by positivity)] at h
  have he := abs_le.mp h
  rw [coord_eq]
  constructor
  · rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ (by positivity)]
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith

theorem coord_dist (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) :
    dist x y ^ 2 = 4 * n * (1 - coord x y) := by
  rw [dist_eq_norm, norm_sub_sq_real, hx, hy, Real.sq_sqrt (by positivity), coord_eq]
  field_simp
  ring

theorem coord_grad (x : Amb n) : gradient (coord x) = fun _ => axis x := by
  funext y
  apply ext_inner_right ℝ
  intro u
  rw [inner_gradient_left]
  have hd : HasFDerivAt (coord x) (innerSL ℝ (axis x)) y :=
    (innerSL ℝ (axis x)).hasFDerivAt.const_add (1/2:ℝ)
  rw [hd.fderiv]
  rfl

theorem coord_hess (hn : 0 < n) (x : Amb n) (hy : ‖y‖ = Real.sqrt n) :
    hessS (coord x) y = -( (n:ℝ)⁻¹ * ⟪y,axis x⟫_ℝ) • proj y := by
  ext1 u
  rw [hessS_apply hn hy (coord_smooth x),coord_grad, (hasFDerivAt_const (𝕜 := ℝ) (axis x) y).fderiv]
  simp

theorem coord_Lop (hn : 0 < n) (x : Amb n) (hy : ‖y‖ = Real.sqrt n) {A : Amb n → End n}
    (hA : Admissible y (A y)) : Lop A (coord x) y = coord x y - 1/2 := by
  rw [Lop, coord_hess hn x hy, ContinuousLinearMap.comp_smul, comp_proj_of_annihilates hA.1,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, hA.2.2.2.2,coord,real_inner_comm]
  field_simp
  ring

theorem axis_sq (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) : ⟪axis x,axis x⟫_ℝ = 1 / (4*n) := by
  rw [axis,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,
    Real.sq_sqrt (by positivity)]
  field_simp; norm_num

theorem coord_projected (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (y : Amb n) :
    ⟪proj y (axis x),axis x⟫_ℝ = diffusion n (coord x y) := by
  rw [proj_apply,inner_sub_left,real_inner_smul_left,real_inner_smul_left,axis_sq hn hx,
    real_inner_comm (axis x) y,diffusion,coord]
  ring

theorem coord_stress_le (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    {T : End n} (h : Admissible y T) :
    ⟪T (axis x),axis x⟫_ℝ ≤ diffusion n (coord x y) := by
  have he : T (proj y (axis x)) = T (axis x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates h.1) _
  have hq := h.2.2.2.1 (proj y (axis x))
  rw [he, h.2.1, he, ← h.2.1, ← real_inner_self_eq_norm_sq, ← inner_proj_both hn hy,
    coord_projected hn hx] at hq
  exact hq

end YauGap.Heat
