module
public import R552.ActualUniformFullRatio
public import R552.ActualToothConformalDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformHerglotz_positive_re {p : ℝ} (hp : 0<p) {w : ℂ} (hw : ‖w‖<1) :
    0<(uniformHerglotz p w).re := by
  let z (x : CirclePoint) : ℂ := AddCircle.toCircle x
  let f (x : CirclePoint) := toothKernel w (z x)*(uniformWeight p x:ℂ)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (x : CirclePoint) : ‖z x‖=1 := Circle.norm_coe _
  have hden (x : CirclePoint) : z x-w≠0 := sub_ne_zero.mpr (fun h => by have he := hu x; rw [h] at he; linarith)
  have hf : Continuous f := (actual_toothKernel_inside_continuous hw).mul
    (Complex.continuous_ofReal.comp (uniformWeight_continuous hp))
  have he (x : CirclePoint) : (f x).re=poissonKernel 0 w (z x)*uniformWeight p x := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    change (f x).re=(herglotzRieszKernel 0 w (z x)).re*uniformWeight p x
    rw [←toothKernel_eq_Herglotz]
    simp [f,Complex.mul_re]
  have hnn (x : CirclePoint) : 0≤(f x).re := by
    rw [he,poissonKernel_def,sub_zero,sub_zero,hu]
    exact mul_nonneg (div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _))
      (Real.rpow_nonneg (uniformChord_nonnegative _) _)
  let x : CirclePoint := Real.pi
  have hfp : 0<(f x).re := by
    rw [he,poissonKernel_def,sub_zero,sub_zero,hu]
    exact mul_pos (div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr (hden x))))
      (by simp [x,uniformWeight,uniformChord_one])
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Complex.continuous_re.comp hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _) hnn hfp.ne'
  have hfint : Integrable f circleProbability := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [uniformHerglotz_haar]
  change 0<RCLike.re (∫ x,f x ∂circleProbability)
  rw [←integral_re hfint]
  exact hi

theorem uniformForcing_re_pos {p : ℝ} (hp : 0<p) : 0<(uniformForcing p).re := by
  unfold uniformForcing
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_pos (by linarith) (uniformMoment_positive hp)

/-- Original uniform comparison map, parameterized by angular coordinate z=2πw.
Its horizontal period is πp; the offset is π−πp/2. -/
def uniformToothMap (p : ℝ) (z : ℂ) : ℂ :=
    (p/2:ℝ)*z+(Real.pi-Real.pi*p/2:ℝ)+
    Complex.I*((p:ℂ)*periodicRootLog 1 z-Complex.log (uniformHerglotz p (periodicExp z))-
      (p*Real.log 2:ℝ))

theorem uniformToothMap_derivative {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) :
    HasDerivAt (uniformToothMap p) (uniformForcing p/(uniformHerglotz p (periodicExp z))) z := by
  let w := periodicExp z
  let H := uniformHerglotz p
  have hw : ‖w‖<1 := periodicExp_norm_lt hz
  have hP : 0<(H w).re := uniformHerglotz_positive_re (by linarith) hw
  have hH0 : H w≠0 := by intro h; simp [h] at hP
  have hH : HasDerivAt H (deriv H w) w :=
    (uniformHerglotz_hasDerivAt (by linarith : 0<p) hw).differentiableAt.hasDerivAt
  have hHd := (Complex.hasDerivAt_log (show H w∈Complex.slitPlane from Or.inl hP)).comp z
    (hH.comp z (periodicExp_derivative z))
  have h := (((hasDerivAt_id z).const_mul ((p/2:ℝ):ℂ)).add_const ((Real.pi-Real.pi*p/2:ℝ):ℂ)).add
    ((((periodicRootLog_derivative (s:=1) (by simp) hz).const_mul (p:ℂ)).sub hHd).sub_const ((p*Real.log 2:ℝ):ℂ) |>.const_mul Complex.I)
  have hode := actual_uniform_Herglotz_ODE hp hw
  have hcoeff : toothKernel 1 w=-1-2*w/(1-w) := by
    have hw1 : w-1≠0 := sub_ne_zero.mpr (by intro he; rw [he,norm_one] at hw; linarith)
    unfold toothKernel
    field_simp [hw1,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hw1))]
    ring
  convert h using 1
  · funext u
    rfl
  · rw [mul_one]
    change uniformForcing p/H w=(p/2:ℝ)+Complex.I*((p:ℂ)*(-Complex.I*w/(1-w))-(H w)⁻¹*(deriv H w*(Complex.I*w)))
    calc _=(w*deriv H w-(p/2:ℝ)*toothKernel 1 w*H w)/H w := by
          rw [hode]; unfold uniformForcing; ring
      _=_ := by
        rw [hcoeff]
        rw [Complex.ofReal_div,Complex.ofReal_ofNat]
        field_simp [hH0]
        ring_nf
        simp [Complex.I_sq]

theorem uniformToothMap_deriv_re_pos {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) :
    0<(deriv (uniformToothMap p) z).re := by
  rw [(uniformToothMap_derivative hp hz).deriv,Complex.div_re]
  have hH := uniformHerglotz_positive_re (by linarith : 0<p) (periodicExp_norm_lt hz)
  have hi : (uniformForcing p).im=0 := by unfold uniformForcing; simp [Complex.mul_im]
  rw [hi,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (uniformForcing_re_pos (by linarith)) hH) (Complex.normSq_pos.mpr (by intro h; simp [h] at hH))

theorem uniformToothMap_injOn {p : ℝ} (hp : 1<p) :
    InjOn (uniformToothMap p) upperHalfPlane := by
  intro x hx y hy hxy
  by_contra hne
  let F := uniformToothMap p
  let q (t : ℝ) : ℂ := x+(t:ℂ)*(y-x)
  let g (t : ℝ) : ℝ := (F (q t)/(y-x)).re
  have hv : y-x≠0 := sub_ne_zero.mpr (Ne.symm hne)
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : q t∈upperHalfPlane := by
    change 0<(q t).im
    simp [q,Complex.add_im,Complex.mul_im,Complex.sub_im]
    have h : 0≤1-t := by linarith [ht.2]
    have hx' : 0<x.im := hx
    have hy' : 0<y.im := hy
    have ht' : 0≤t := ht.1
    have H := mul_nonneg h hx'.le
    rcases lt_or_eq_of_le ht' with h0|h0
    · nlinarith [mul_pos h0 hy']
    · subst t; simpa using hx'
  have hlin (t : ℝ) : HasDerivAt q (y-x) t := by
    have H := (hasDerivAt_const t x).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (y-x))
    change HasDerivAt q (0 + (1:ℂ)*(y-x)) t at H
    simpa only [zero_add,one_mul] using H
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (deriv F (q t)).re t := by
    have hF : HasDerivAt F (deriv F (q t)) (q t) := by
      exact (uniformToothMap_derivative hp (hq t ht)).differentiableAt.hasDerivAt
    have H := ((hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hlin t)).div_const (y-x)
    have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
    have H'' := H'
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hv] at H''
    exact H''
  have hmono : StrictMonoOn g (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact uniformToothMap_deriv_re_pos hp (hq t (interior_subset ht))
  have hlt := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  simp [g,q,F,hxy] at hlt

end R552
