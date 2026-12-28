module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology
def smallTanh (x:ℝ) := Real.sinh x/Real.cosh x

theorem smallTanh_deriv (x:ℝ) : HasDerivAt smallTanh (1-smallTanh x^2) x := by
  unfold smallTanh
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  field_simp [(Real.cosh_pos x).ne']
  <;> ring

theorem smallTanh_zero : smallTanh 0=0 := by simp [smallTanh]

theorem smallTanh_range {x:ℝ} (hx:0≤x) : 0≤smallTanh x ∧ smallTanh x≤1 := by
  unfold smallTanh
  have hc := Real.cosh_pos x
  have h := Real.exp_pos (-x)
  constructor
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) hc.le
  · apply (div_le_iff₀ hc).mpr
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith

theorem smallTanh_mono : Monotone smallTanh := by
  apply monotone_of_deriv_nonneg
  · exact fun x=>(smallTanh_deriv x).differentiableAt
  · intro x
    rw [(smallTanh_deriv x).deriv]
    unfold smallTanh
    have H := Real.cosh_sq_sub_sinh_sq x
    rw [div_pow]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0<Real.cosh x^2)).mpr
    nlinarith

theorem smallTanh_cubic {x:ℝ} (hx:0≤x) : x-x^3/3≤smallTanh x ∧ smallTanh x≤x := by
  have hU : ∀ y:ℝ,0≤y→smallTanh y≤y := by
    intro y hy
    have hM : MonotoneOn (fun x:ℝ=>x-smallTanh x) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun x hx=>((hasDerivAt_id x).sub (smallTanh_deriv x)).continuousAt.continuousWithinAt
      · exact fun x hx=>((hasDerivAt_id x).sub (smallTanh_deriv x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have H := (hasDerivAt_id x).sub (smallTanh_deriv x)
        have h : id-smallTanh=(fun x=>x-smallTanh x) := by funext x; rfl
        rw [h] at H
        rw [H.deriv]
        nlinarith [sq_nonneg (smallTanh x)]
    have H := hM (show (0:ℝ)∈Ici 0 from le_rfl) hy hy
    change 0-smallTanh 0≤y-smallTanh y at H
    rw [smallTanh_zero] at H
    linarith
  refine ⟨?_,hU x hx⟩
  have hM : MonotoneOn (fun x:ℝ=>smallTanh x-(x-x^3/3)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro y hy; exact (((smallTanh_deriv y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).fun_pow' 3).div_const 3))).continuousAt.continuousWithinAt)
    · intro y hy; exact (((smallTanh_deriv y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).fun_pow' 3).div_const 3))).differentiableAt.differentiableWithinAt)
    · intro y hy
      have H := (smallTanh_deriv y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).fun_pow' 3).div_const 3))
      have h : smallTanh-(id-(fun z=>id z^3/3))=(fun z=>smallTanh z-(z-z^3/3)) := by funext z; rfl
      rw [h] at H
      rw [H.deriv]
      have hy' : 0≤y := interior_subset hy
      have hh := mul_self_le_mul_self (smallTanh_range hy').1 (hU y hy')
      norm_num [Finset.sum_range_succ,id_eq] at *
      nlinarith
  have H := hM (show (0:ℝ)∈Ici 0 from le_rfl) hx hx
  change smallTanh 0-(0-(0:ℝ)^3/3)≤smallTanh x-(x-x^3/3) at H
  rw [smallTanh_zero] at H
  linarith

theorem smallTanh_half_formula (y:ℝ) : Real.sinh y/(Real.cosh y+1)=smallTanh (y/2) := by
  let t:=y/2
  have H := Real.cosh_sq_sub_sinh_sq t
  have hy:y=2*t := by dsimp [t]; ring
  conv_lhs => rw [hy,Real.sinh_two_mul,Real.cosh_two_mul]
  change _=smallTanh t
  unfold smallTanh
  field_simp [(Real.cosh_pos t).ne',
    show Real.cosh t^2+Real.sinh t^2+1≠0 by positivity]
  nlinarith [congrArg (fun z:ℝ=>Real.sinh t*z) H]
end R552
