module
public import R552.ActualUniformHerglotzODE
public import R552.ActualToothBoundaryExtension
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformHerglotz_haar (p : ℝ) (w : ℂ) :
    uniformHerglotz p w=
      ∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ)*
        (uniformComplexWeight p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability := by
  unfold uniformHerglotz
  rw [actual_circleAverage_haar]
  simp_rw [toothKernel_eq_Herglotz]

theorem uniformComplexWeight_lipschitz {p : ℝ} (hp : 1<p) :
    ∃ L : NNReal, LipschitzOnWith L (uniformComplexWeight p) (Metric.closedBall 0 1) := by
  have hf : ContDiff ℝ 1 (uniformComplexWeight p) := by
    unfold uniformComplexWeight
    have he (z : ℂ) : (‖1-z‖/2)^p=‖(1-z)/(2:ℂ)‖^p := by rw [norm_div]; norm_num
    simp_rw [he]
    exact (contDiff_norm_rpow hp).comp ((contDiff_const.sub contDiff_id).div_const _)
  exact hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 1) (ProperSpace.isCompact_closedBall 0 1)

theorem actual_uniform_radialRegularized_inside {p : ℝ} (hp : 1<p) {r : ℝ} {u : ℂ}
    (hr : 1/2≤r) (hr1 : r<1) (hu : ‖u‖=1) :
    radialHerglotzRegularized (uniformComplexWeight p) (r,u)=uniformHerglotz p ((r:ℂ)*u) := by
  let W := uniformComplexWeight p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let K (t : CirclePoint) := toothKernel (r:ℂ) (z t)
  have hR : ‖(r:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; exact hr1
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hK : Continuous K := actual_toothKernel_inside_continuous hR
  have hW := uniformComplexWeight_continuous (by linarith : 0<p)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hi₁ : Integrable (fun t => K t*(W (u*z t):ℂ)) circleProbability :=
    (hK.mul (Complex.continuous_ofReal.comp (hW.comp (continuous_const.mul hz)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun t => K t*(W u:ℂ)) circleProbability :=
    (hK.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrot := actual_circle_rotated_integral (fun ζ => toothKernel ((r:ℂ)*u) ζ*(W ζ:ℂ)) hu
  have he (t : CirclePoint) : toothKernel ((r:ℂ)*u) (u*z t)*(W (u*z t):ℂ)=K t*(W (u*z t):ℂ) := by
    rw [toothKernel_rotation hu0]
  change (∫ t,toothKernel ((r:ℂ)*u) (u*z t)*(W (u*z t):ℂ) ∂circleProbability)=_ at hrot
  simp_rw [he] at hrot
  rw [uniformHerglotz_haar,←hrot]
  change (W u:ℂ)+∫ t,K t*((W (u*z t)-W u:ℝ):ℂ) ∂circleProbability=∫ t,K t*(W (u*z t):ℂ) ∂circleProbability
  simp_rw [Complex.ofReal_sub,mul_sub]
  rw [integral_sub hi₁ hi₂,integral_mul_const,actual_toothKernel_mean hR,one_mul]
  ring

theorem actual_uniform_radialRegularized_boundary_re {p : ℝ} (hp : 1<p) {u : ℂ} (hu : ‖u‖=1) :
    (radialHerglotzRegularized (uniformComplexWeight p) (1,u)).re=uniformComplexWeight p u := by
  let W := uniformComplexWeight p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let F (t : CirclePoint) := toothKernel 1 (z t)*((W (u*z t)-W u:ℝ):ℂ)
  obtain ⟨L,hL⟩ := uniformComplexWeight_lipschitz hp
  have hc : Continuous W := uniformComplexWeight_continuous (by linarith : 0<p)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hf : StronglyMeasurable F := by
    unfold F toothKernel
    exact (((hz.add continuous_const).measurable.div (hz.sub continuous_const).measurable).mul
      (Complex.continuous_ofReal.comp ((hc.comp (continuous_const.mul hz)).sub continuous_const)).measurable).stronglyMeasurable
  have hq : ((1:ℝ),u)∈radialParameterSet := ⟨by norm_num,mem_sphere_zero_iff_norm.mpr hu⟩
  have hi : Integrable F circleProbability := by
    apply (integrable_const (4*(L:ℝ))).mono' hf.aestronglyMeasurable
    filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    exact regularizedKernel_bound hL hq (Circle.norm_coe _) ht
  have he (t : CirclePoint) : (F t).re=0 := by
    unfold F
    rw [Complex.mul_re,toothKernel_unit_re (Circle.norm_coe _) norm_one,Complex.ofReal_re,Complex.ofReal_im]
    ring
  change ((W u:ℂ)+∫ t,F t ∂circleProbability).re=W u
  rw [Complex.add_re,Complex.ofReal_re]
  change W u+RCLike.re (∫ t,F t ∂circleProbability)=W u
  rw [←integral_re hi]
  change W u+(∫ t,(F t).re ∂circleProbability)=W u
  simp [he]

theorem actual_uniform_radialRegularized_boundary_zero_weight {p : ℝ} (hp : 1<p) {u : ℂ}
    (hu : ‖u‖=1) (hzero : uniformComplexWeight p u=0) :
    radialHerglotzRegularized (uniformComplexWeight p) (1,u)=uniformHerglotz p u := by
  let W := uniformComplexWeight p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hrot := actual_circle_rotated_integral (fun ζ => toothKernel u ζ*(W ζ:ℂ)) hu
  have he (t : CirclePoint) : toothKernel u (u*z t)*(W (u*z t):ℂ)=toothKernel 1 (z t)*(W (u*z t):ℂ) := by
    simpa only [one_mul] using congrArg (fun a => a*(W (u*z t):ℂ)) (toothKernel_rotation hu0 1 (z t))
  change (∫ t,toothKernel u (u*z t)*(W (u*z t):ℂ) ∂circleProbability)=_ at hrot
  simp_rw [he] at hrot
  rw [uniformHerglotz_haar,←hrot]
  change (W u:ℂ)+∫ t,toothKernel 1 (z t)*((W (u*z t)-W u:ℝ):ℂ) ∂circleProbability=_
  change W u=0 at hzero
  simp [hzero]

def uniformBoundaryValue (p : ℝ) (u : ℂ) : ℂ :=
    radialHerglotzRegularized (uniformComplexWeight p) (1,u)

theorem actual_uniformBoundaryValue_re {p : ℝ} (hp : 1<p) {u : ℂ} (hu : ‖u‖=1) :
    (uniformBoundaryValue p u).re=uniformComplexWeight p u := actual_uniform_radialRegularized_boundary_re hp hu


end R552
