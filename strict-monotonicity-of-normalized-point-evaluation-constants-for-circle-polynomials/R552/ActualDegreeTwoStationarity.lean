module
public import R552.ActualDegreeTwoArcsine
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace Interval

def degreeTwoSigned (p x : ℝ) : ℝ := x*|x|^(p-2)
def degreeTwoJ (p x : ℝ) : ℝ := degreeTwoSigned p x*(1-x)
def degreeTwoSlope : CircleCoeff 2 := ![(1/2:ℂ),(-1:ℂ),(1/2:ℂ)]

theorem degreeTwoSlope_eval (z : ℂ) (hz : ‖z‖=1) :
    coeffEval degreeTwoSlope z=z*((z.re-1:ℝ):ℂ) := by
  have he := degreeTwoCoeff_eval 1 z hz
  simp [degreeTwoCoeff,degreeTwoSlope,coeffEval,Fin.sum_univ_succ,degreeTwoValue] at he ⊢
  push_cast
  linear_combination he

theorem degreeTwoSigned_continuous {p:ℝ} (hp:2≤p) : Continuous (degreeTwoSigned p) :=
  continuous_id.mul (continuous_abs.rpow_const fun _=>Or.inr (by linarith))

theorem degreeTwoJ_continuous {p:ℝ} (hp:2≤p) : Continuous (degreeTwoJ p) :=
  (degreeTwoSigned_continuous hp).mul (continuous_const.sub continuous_id)

theorem degreeTwo_stationarity (p : StrictExponent) (hp:2≤(p:ℝ)) {l : ℝ}
    (hform : normalizedExtremizer 2 p=degreeTwoCoeff l) :
    (∫ x in 1-2*l..1,degreeTwoJ p x*degreeTwoWeight l x)=0 := by
  have hl : 0<l := lt_trans (by norm_num) (degreeTwo_extremizer_parameter_pos p hform)
  let a := normalizedExtremizer 2 p
  have hs : coeffEval degreeTwoSlope 1=0 := by norm_num [degreeTwoSlope,coeffEval,Fin.sum_univ_succ]
  have h := actual_point_stationarity p.2 a degreeTwoSlope (normalizedExtremizer_spec 2 p).1 hs
    (normalizedExtremizer_spec 2 p).2.1
  have he (x:CirclePoint) :
      powerVariation p (coeffBoundary a x) (coeffBoundary degreeTwoSlope x) =
        -(p:ℝ)/l*degreeTwoJ p (degreeTwoValue l (AddCircle.toCircle x:ℂ).re) := by
    let z : ℂ := AddCircle.toCircle x
    have hz : ‖z‖=1 := Circle.norm_coe _
    change powerVariation p (coeffEval a z) (coeffEval degreeTwoSlope z) = _
    rw [show a=degreeTwoCoeff l from hform,degreeTwoCoeff_eval _ _ hz,degreeTwoSlope_eval _ hz,powerVariation,
      norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,real_inner_common_factor,hz]
    unfold degreeTwoJ degreeTwoSigned degreeTwoValue
    field_simp
    ring
  simp_rw [he,integral_const_mul,degreeTwo_circle_arcsine l hl _ (degreeTwoJ_continuous hp)] at h
  exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one p.2))) hl.ne') |> fun h =>
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero Real.pi_ne_zero)

end R552
