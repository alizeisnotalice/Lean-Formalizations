module
public import R552.ActualUniformOneFinite
public import R552.ActualUniformMonotonicity
public import R552.ActualSmallExponentialPrimitive
public import R552.ActualSmallLowerGData
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

theorem uniformHeightR_differentiable {p η:ℝ} (hp:0<p) (hη:0<η) :
    DifferentiableAt ℝ (uniformHeightR p) η := by
  let ρ (x:ℝ):=Real.exp (-2*Real.pi*x)
  let F (x:ℝ):=(uniformHerglotz p (ρ x:ℂ)).re/uniformMoment p
  have hρ:0<ρ η := Real.exp_pos _
  have hρ1:ρ η<1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hnorm:‖(ρ η:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]; exact hρ1
  have hD := (uniformHerglotz_hasDerivAt hp hnorm).differentiableAt.restrictScalars ℝ
  have hρD : DifferentiableAt ℝ (fun x:ℝ=>(ρ x:ℂ)) η :=
    Complex.ofRealCLM.differentiableAt.comp η (((hasDerivAt_id η).const_mul (-2*Real.pi)).exp.differentiableAt)
  have hFD : DifferentiableAt ℝ F η := (Complex.reCLM.differentiableAt.comp η (hD.comp η hρD)).div_const _
  apply hFD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hη] with x hx
  have hx':0<x := hx
  unfold F
  rw [uniformHerglotz_real (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos] : -2*Real.pi*x<0)) hp,
    Complex.ofReal_re]
  unfold uniformHeightR
  field_simp [(uniformMoment_positive hp).ne']

theorem uniformHeightR_deriv_nonnegative {p x:ℝ} (hp:0<p) (hx:0<x) :
    0≤deriv (uniformHeightR p) x := by
  have hM : MonotoneOn (uniformHeightR p) (Ioi 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with he|hlt
    · rw [he]
    · exact (uniformHeightR_height_strict hp hx hlt).le
  rw [←derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
  exact hM.derivWithin_nonneg

theorem smallFiniteExpDeficit_le_R {p x:ℝ} (hp:1<p) (hx:0<x) (N:ℕ) :
    smallFiniteExpDeficit N x≤1-uniformHeightR p x := by
  have he:0<Real.exp (-2*Real.pi*x) := Real.exp_pos _
  have he' : Real.exp (-2*Real.pi*x)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have H:=uniformOneFinite_lower he he' N
  have hR:=uniformRadiusR_exponent_strict (by norm_num : 0<(1:ℝ)) hp he he'
  unfold smallFiniteExpDeficit uniformHeightR
  refine le_trans ?_ (show 1-uniformRadiusR 1 (Real.exp (-2*Real.pi*x))≤_ by linarith)
  convert H using 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold smallFiniteExpWeight smallFiniteExpRate
  push_cast
  rw [←Real.exp_nat_mul]
  push_cast
  rw [show -(2*Real.pi*(j+1:ℝ))*x=(j+1:ℝ)*(-2*Real.pi*x) by ring]
  ring

theorem smallFiniteExpL_physical_le {n:ℕ} {p x:ℝ} (hp:1<p) (hx:0<x) (N:ℕ) :
    deriv (smallFiniteExpL N (smallMiddleLowerA n) (smallMiddleLowerB n) (smallMiddleLowerG n)) x≤
      (1-uniformHeightR p x)*deriv (smallMiddleLowerG n) x := by
  refine (smallFiniteExpL_deriv_le (smallMiddleLowerG_diff n x) N _ _ (smallMiddleLowerG_cubic n hx.le)).trans ?_
  exact mul_le_mul_of_nonneg_right (smallFiniteExpDeficit_le_R hp hx N) (smallMiddleLowerG_mono n).deriv_nonneg

end R552
