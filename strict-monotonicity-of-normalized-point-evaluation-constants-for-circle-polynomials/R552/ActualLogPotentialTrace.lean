module
public import R552.ActualLogPotentialBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_logPotentialKernel_integrable {n : ℕ} (p : StrictExponent) (s : ℂ) :
    Integrable (fun t : CirclePoint=>Complex.log (1-s/(AddCircle.toCircle t:ℂ))*
      (normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ)) circleProbability := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let W := normalizedExtremalWeight n p
  let f (t : CirclePoint) := Complex.log (1-s/z t)*(W (z t):ℂ)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hW := normalizedExtremalWeight_continuous n p
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image (hW.comp hz).norm.continuousOn
  let M := |C|+1
  have hM : 0<M := by dsimp [M]; positivity
  have hbound (t : CirclePoint) : |W (z t)|≤M := by
    have H := hC ⟨t,mem_univ _,rfl⟩
    change ‖W (z t)‖≤C at H
    rw [Real.norm_eq_abs] at H
    dsimp [M]; linarith [le_abs_self C]
  change Integrable f circleProbability
  have hi : Integrable (fun t => (|Real.log ‖z t-s‖|+Real.pi)*M) circleProbability :=
    ((actual_logChord_integrable (s:=s)).abs.add (integrable_const _)).mul_const _
  apply hi.mono' (((measurable_const.sub (measurable_const.div hz.measurable)).clog.mul
    (Complex.continuous_ofReal.comp (hW.comp hz)).measurable).aestronglyMeasurable)
  filter_upwards with t
  have h0 : z t≠0 := by intro h; have H := hu t; rw [h,norm_zero] at H; norm_num at H
  have he : ‖1-s/z t‖=‖z t-s‖ := by rw [show 1-s/z t=(z t-s)/z t by field_simp,norm_div,hu,div_one]
  change ‖Complex.log (1-s/z t)*(W (z t):ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((Complex.norm_le_abs_re_add_abs_im _).trans (by rw [Complex.log_re,Complex.log_im,he]; exact add_le_add le_rfl (Complex.abs_arg_le_pi _)))
    (hbound t) (abs_nonneg _) (by positivity [Real.pi_pos])

theorem actualDiskLogPotential_re {n : ℕ} (p : StrictExponent) (s : ℂ) :
    (actualDiskLogPotential n p s).re=extremalLogRootPotential n p s := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let W := normalizedExtremalWeight n p
  change (Complex.log (1-s)-(∫ t,Complex.log (1-s/z t)*(W (z t):ℂ) ∂circleProbability)).re=_
  rw [Complex.sub_re,Complex.log_re]
  change Real.log ‖1-s‖-RCLike.re (∫ t,Complex.log (1-s/z t)*(W (z t):ℂ) ∂circleProbability)=_
  rw [←integral_re (actual_logPotentialKernel_integrable p s)]
  have he (t : CirclePoint) : (Complex.log (1-s/z t)*(W (z t):ℂ)).re=
      extremalDensity n p t*Real.log ‖z t-s‖/circleMinimum n p := by
    have h0 : z t≠0 := by
      intro h; have H : ‖z t‖=1 := Circle.norm_coe _; rw [h,norm_zero] at H; norm_num at H
    have hu : ‖z t‖=1 := Circle.norm_coe _
    have hnorm : ‖1-s/z t‖=‖z t-s‖ := by rw [show 1-s/z t=(z t-s)/z t by field_simp,norm_div,hu,div_one]
    rw [Complex.mul_re,Complex.log_re,hnorm,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change Real.log ‖z t-s‖*normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ)=_
    rw [normalizedExtremalWeight_boundary]
    ring
  change Real.log ‖1-s‖-(∫ t,(Complex.log (1-s/z t)*(W (z t):ℂ)).re ∂circleProbability)=_
  simp_rw [he]
  rw [integral_div]
  rfl

def actualAngularLogPotential (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    actualDiskLogPotential n p (periodicExp z)

def actualBoundaryPotential (n : ℕ) (p : StrictExponent) (t : ℝ) : ℝ :=
    (actualAngularLogPotential n p (t:ℂ)).re

theorem actualAngularLogPotential_derivative {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    HasDerivAt (actualAngularLogPotential n p)
      (-(Complex.I*periodicExp z)*diskToothHerglotz n p (periodicExp z)/(1-periodicExp z)^2) z := by
  have H := (actualDiskLogPotential_deriv (n:=n) p (periodicExp_norm_lt hz)).comp z (periodicExp_derivative z)
  convert H using 1
  · rfl
  ring

theorem actualAngularLogPotential_boundary_limit {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    Tendsto (actualAngularLogPotential n p) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (actualAngularLogPotential n p (t:ℂ))) :=
  (actualDiskLogPotential_boundary_limit p (periodicExp_real_unit t) (periodicExp_real_ne_one ht hT)).comp periodicExp_tendsto_disk

theorem actualAngularLogPotential_boundary_deriv_limit {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    Tendsto (fun z => deriv (actualAngularLogPotential n p) z) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝 (Complex.I*toothBoundaryValue n p (periodicExp t)/((4*Real.sin (t/2)^2:ℝ):ℂ))) := by
  let w := periodicExp (t:ℂ)
  have hW : Tendsto periodicExp (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 w) := (periodicExp_derivative t).continuousAt.continuousWithinAt
  have hH := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp periodicExp_tendsto_disk
  have h0 : 1-w≠0 := sub_ne_zero.mpr (periodicExp_real_ne_one ht hT).symm
  have H := (((hW.const_mul Complex.I).neg.mul hH).div ((tendsto_const_nhds.sub hW).pow 2) (pow_ne_zero _ h0))
  have he : (1-w)^2= -w*((4*Real.sin (t/2)^2:ℝ):ℂ) := by
    let v := periodicExp ((t:ℂ)/2)
    have hv : v^2=w := by unfold v w periodicExp; rw [pow_two,←Complex.exp_add]; congr 1; ring
    rw [←hv,show (1-v^2)^2=(-2*Complex.I*v*(Real.sin (t/2):ℂ))^2 by rw [stripTanExp_real_sine]]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hw0 : w≠0 := Complex.exp_ne_zero _
  have hsin : Real.sin (t/2)≠0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hE : -(Complex.I*w)*toothBoundaryValue n p w/(1-w)^2=
       Complex.I*toothBoundaryValue n p w/((4*Real.sin (t/2)^2:ℝ):ℂ) := by
    rw [he]; field_simp [hw0,Complex.ofReal_ne_zero.mpr hsin]
  rw [hE] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actualAngularLogPotential_derivative p hz).deriv.symm
end R552
