module
public import R552.ActualSmallMiddleHorizontal
public import R552.ActualSmallExponentNumericalBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem comparisonChord_den_normSq (z:ℂ) : Complex.normSq (1-periodicExp z)=
    2*Real.exp (-z.im)*(Real.cosh z.im-Real.cos z.re) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
    periodicExp_im_formula,smallStripPoisson_real_exp,Real.cosh_eq]
  have h1 : Real.exp (-z.im)*Real.exp z.im=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  nlinarith [Real.sin_sq_add_cos_sq z.re,
    congrArg (fun s:ℝ=>Real.exp (-z.im)^2*s) (Real.sin_sq_add_cos_sq z.re)]

theorem comparisonChord_denom_pos {z:ℂ} (hz:0<z.im) : 0<Real.cosh z.im-Real.cos z.re := by
  have H := Real.cosh_pos z.im
  have hC := Real.one_lt_cosh.mpr (ne_of_gt hz)
  linarith [Real.cos_le_one z.re]

theorem actualComparisonChord_norm {z:ℂ} (hz:0<z.im) : ‖actualComparisonChord z‖=
    1/(2*(Real.cosh z.im-Real.cos z.re)) := by
  rw [actualComparisonChord,norm_div,norm_neg,norm_pow,←Complex.normSq_eq_norm_sq,
    actual_periodicExp_norm,comparisonChord_den_normSq]
  field_simp [Real.exp_ne_zero,(comparisonChord_denom_pos hz).ne']

theorem actualComparisonU_formula {z:ℂ} (hz:0<z.im) : actualComparisonU z=
    Real.sinh z.im/(Real.cosh z.im-Real.cos z.re) := by
  let w:=periodicExp z
  have hw : Complex.normSq w=Real.exp (-z.im)^2 := by rw [Complex.normSq_eq_norm_sq,actual_periodicExp_norm]
  unfold actualComparisonU
  rw [Complex.div_re]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,zero_add,zero_sub]
  rw [←add_div]
  have hnum : (1+w.re)*(1-w.re)+w.im*(-w.im)=1-Real.exp (-z.im)^2 := by
    rw [Complex.normSq_apply] at hw
    nlinarith
  change ((1+w.re)*(1-w.re)+w.im*(-w.im))/Complex.normSq (1-periodicExp z)=_
  rw [hnum,comparisonChord_den_normSq,Real.sinh_eq]
  have h1 : Real.exp (-z.im)*Real.exp z.im=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  field_simp [Real.exp_ne_zero,(comparisonChord_denom_pos hz).ne']
  nlinarith
end R552
