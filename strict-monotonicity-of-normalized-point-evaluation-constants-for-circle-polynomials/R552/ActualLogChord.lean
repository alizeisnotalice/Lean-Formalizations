module
public import R552.ActualInteriorLogPotential
public import R552.ActualToothNormalComparison
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate Interval

theorem actual_logChord_integrable {s : ℂ} :
    Integrable (fun t : CirclePoint => Real.log ‖(AddCircle.toCircle t:ℂ)-s‖) circleProbability := by
  let f (t : CirclePoint) := Real.log ‖(AddCircle.toCircle t:ℂ)-s‖
  have hf : Measurable f := ((continuous_induced_dom.comp AddCircle.continuous_toCircle).sub continuous_const).norm.measurable.log
  have hC : CircleIntegrable (fun z : ℂ => Real.log ‖z-s‖) 0 1 :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn).circleIntegrable_log_norm
  have hC' := hC
  rw [circleIntegrable_def,intervalIntegrable_iff,uIoc_of_le (by positivity : 0≤2*Real.pi)] at hC'
  have hmp := AddCircle.measurePreserving_mk (2*Real.pi) 0
  rw [zero_add] at hmp
  have hint : Integrable (f ∘ ((↑):ℝ→CirclePoint)) (volume.restrict (Ioc 0 (2*Real.pi))) := by
    apply hC'.congr
    filter_upwards with t
    change Real.log ‖circleMap 0 1 t-s‖=Real.log ‖(AddCircle.toCircle (t:CirclePoint):ℂ)-s‖
    rw [circle_toCircle_real]
    simp [circleMap]
  have hvol : Integrable f (volume : Measure CirclePoint) :=
    (hmp.integrable_comp hf.aestronglyMeasurable).mp hint
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hvol
  exact (integrable_smul_measure ((ENNReal.ofReal_pos.mpr (by positivity : 0<2*Real.pi)).ne')
    ENNReal.ofReal_ne_top).mp hvol

theorem actual_radialLogKernel_bound {u : ℂ} (hu : ‖u‖=1) (hu1 : u≠1) {r : ℝ}
    (hr : r∈Icc (1/2:ℝ) 1) :
    ‖Complex.log (1-(r:ℂ)/u)‖≤|Real.log ‖u-1‖|+2*Real.log 2+Real.pi := by
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hnorm : ‖1-(r:ℂ)/u‖=‖u-(r:ℂ)‖ := by
    rw [show 1-(r:ℂ)/u=(u-(r:ℂ))/u by field_simp, norm_div,hu,div_one]
  have hlow : ‖u-1‖/2≤‖u-(r:ℂ)‖ := by
    have H := radial_unit_chord_lower hu (s:=1) norm_one hr.1
    simpa using H
  have hhigh : ‖u-(r:ℂ)‖≤2 := by
    have H := norm_sub_le u (r:ℂ)
    rw [hu,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.1])] at H
    linarith [hr.2]
  have hp : 0<‖u-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu1)
  have hp' : 0<‖u-(r:ℂ)‖ := (half_pos hp).trans_le hlow
  have hL := Real.log_le_log (half_pos hp) hlow
  rw [Real.log_div hp.ne' (by norm_num : (2:ℝ)≠0)] at hL
  have hH := Real.log_le_log hp' hhigh
  have habs : |Real.log ‖u-(r:ℂ)‖|≤|Real.log ‖u-1‖|+2*Real.log 2 := abs_le.mpr
    ⟨by linarith [neg_le_abs (Real.log ‖u-1‖),Real.log_nonneg (by norm_num : (1:ℝ)≤2)],
     by linarith [abs_nonneg (Real.log ‖u-1‖),Real.log_nonneg (by norm_num : (1:ℝ)≤2)]⟩
  calc
    _≤|(Complex.log (1-(r:ℂ)/u)).re|+|(Complex.log (1-(r:ℂ)/u)).im| := Complex.norm_le_abs_re_add_abs_im _
    _≤_ := by rw [Complex.log_re,Complex.log_im,hnorm]; exact add_le_add habs (Complex.abs_arg_le_pi _)

theorem actual_radialLogKernel_slit {u : ℂ} (hu : ‖u‖=1) (hu1 : u≠1) {r : ℝ}
    (hr : r∈Icc (1/2:ℝ) 1) : 1-(r:ℂ)/u∈Complex.slitPlane := by
  have h1 : u⁻¹=conj u := (unit_conj_inv hu).symm
  rw [div_eq_mul_inv,h1]
  apply Or.inl
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,zero_mul,sub_zero]
  have h := unit_real_lt_one hu hu1
  by_cases H : 0≤u.re
  · nlinarith [mul_le_mul_of_nonneg_right hr.2 H]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤r by linarith [hr.1]) (le_of_not_ge H)]
end R552
