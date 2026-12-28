module
public import R552.ActualHerglotzBoundaryRegularization
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem toothKernel_rotation {u : ℂ} (hu : u≠0) (r z : ℂ) :
    toothKernel (r*u) (u*z)=toothKernel r z := by
  unfold toothKernel
  rw [show u*z+r*u=u*(z+r) by ring,show u*z-r*u=u*(z-r) by ring]
  exact mul_div_mul_left _ _ hu

theorem actual_tooth_radialRegularized_inside {n : ℕ} (p : StrictExponent) {r : ℝ} {u : ℂ}
    (hr : 1/2≤r) (hr1 : r<1) (hu : ‖u‖=1) :
    radialHerglotzRegularized (toothWeight n p) (r,u)=diskToothHerglotz n p ((r:ℂ)*u) := by
  let W := toothWeight n p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let K (t : CirclePoint) := toothKernel (r:ℂ) (z t)
  have hR : ‖(r:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; exact hr1
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hK : Continuous K := actual_toothKernel_inside_continuous hR
  have hW := toothWeight_continuous n p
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
  rw [toothWeight_haar_eq,←hrot]
  change (W u:ℂ)+∫ t,K t*((W (u*z t)-W u:ℝ):ℂ) ∂circleProbability=∫ t,K t*(W (u*z t):ℂ) ∂circleProbability
  simp_rw [Complex.ofReal_sub,mul_sub]
  rw [integral_sub hi₁ hi₂,integral_mul_const,actual_toothKernel_mean hR,one_mul]
  ring

theorem actual_tooth_radialRegularized_boundary_re {n : ℕ} (p : StrictExponent) {u : ℂ} (hu : ‖u‖=1) :
    (radialHerglotzRegularized (toothWeight n p) (1,u)).re=toothWeight n p u := by
  let W := toothWeight n p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let F (t : CirclePoint) := toothKernel 1 (z t)*((W (u*z t)-W u:ℝ):ℂ)
  obtain ⟨L,hL⟩ := actual_toothWeight_lipschitz (n:=n) p
  have hc : Continuous W := toothWeight_continuous n p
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

theorem actual_tooth_radialRegularized_boundary_zero_weight {n : ℕ} (p : StrictExponent) {u : ℂ}
    (hu : ‖u‖=1) (hzero : toothWeight n p u=0) :
    radialHerglotzRegularized (toothWeight n p) (1,u)=diskToothHerglotz n p u := by
  let W := toothWeight n p
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hrot := actual_circle_rotated_integral (fun ζ => toothKernel u ζ*(W ζ:ℂ)) hu
  have he (t : CirclePoint) : toothKernel u (u*z t)*(W (u*z t):ℂ)=toothKernel 1 (z t)*(W (u*z t):ℂ) := by
    simpa only [one_mul] using congrArg (fun a => a*(W (u*z t):ℂ)) (toothKernel_rotation hu0 1 (z t))
  change (∫ t,toothKernel u (u*z t)*(W (u*z t):ℂ) ∂circleProbability)=_ at hrot
  simp_rw [he] at hrot
  rw [toothWeight_haar_eq,←hrot]
  change (W u:ℂ)+∫ t,toothKernel 1 (z t)*((W (u*z t)-W u:ℝ):ℂ) ∂circleProbability=_
  change W u=0 at hzero
  simp [hzero]

def toothBoundaryValue (n : ℕ) (p : StrictExponent) (u : ℂ) : ℂ :=
    radialHerglotzRegularized (toothWeight n p) (1,u)

theorem actual_toothBoundaryValue_re {n : ℕ} (p : StrictExponent) {u : ℂ} (hu : ‖u‖=1) :
    (toothBoundaryValue n p u).re=toothWeight n p u := actual_tooth_radialRegularized_boundary_re p hu

theorem actual_toothBoundaryValue_at_root {n : ℕ} (p : StrictExponent) {u : ℂ}
    (hu : u=1 ∨ u∈(extremalPolynomial n p).roots) : toothBoundaryValue n p u=0 := by
  have hnorm : ‖u‖=1 := hu.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hzero : toothWeight n p u=0 := by
    rcases hu with rfl|hr
    · simp [toothWeight]
    · have h := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hr
      simp [toothWeight,normalizedExtremalWeight,show (extremalPolynomial n p).eval u=0 from h,
        Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
  rw [toothBoundaryValue,actual_tooth_radialRegularized_boundary_zero_weight p hnorm hzero]
  exact hu.elim (fun h => by rw [h]; exact actual_tooth_seam_zero n p) (actual_tooth_root_zero p)

end R552
