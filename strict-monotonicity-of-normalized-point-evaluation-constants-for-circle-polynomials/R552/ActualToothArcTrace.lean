module
public import R552.ActualToothGapBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothCenter (p : StrictExponent) (j : ℕ) : ℝ := Real.pi+Real.pi*(p:ℝ)*j

def toothBoundaryAngle (n : ℕ) (p : StrictExponent) (t : ℝ) : ℝ :=
    (toothBoundaryValue n p (periodicExp t)).arg

theorem actual_toothBoundaryAngle_range {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    |toothBoundaryAngle n p t|<Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (actual_toothGap_boundary_re_pos p ht))

theorem actualToothBoundaryMap_re {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    (toothBoundaryMap n p t).re=toothCenter p (rootsBefore n p t)+toothBoundaryAngle n p t := by
  unfold toothBoundaryMap periodicRootLog toothCenter toothBoundaryAngle
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.log_im,Complex.im_sum,zero_mul,mul_zero,zero_add,add_zero,sub_zero,
    mul_one,one_mul,div_one,Complex.ofReal_zero]
  norm_num
  have h := complex_chord_arg_pos ht.1 ht.2.1
  have hsum := actual_rootChord_arg_sum p ht.1 ht.2.1 ht.2.2
  simp only [Complex.log_im]
  rw [hsum,h]
  ring

theorem tooth_unit_chord_sq {w : ℂ} (hw : ‖w‖=1) : ‖1-w‖^2=2*(1-w.re) := by
  have h : w.re^2+w.im^2=1 := by simpa [Complex.normSq_apply,pow_two] using
    (show Complex.normSq w=1 from by rw [Complex.normSq_eq_norm_sq,hw]; norm_num)
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
  nlinarith

theorem actualToothBoundaryMap_im {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    (toothBoundaryMap n p t).im=Real.log (Real.cos (toothBoundaryAngle n p t)) := by
  let M := circleMinimum n p
  let P := extremalPolynomial n p
  let w := periodicExp (t:ℂ)
  let B := toothBoundaryValue n p w
  have hB : 0<B.re := actual_toothGap_boundary_re_pos p ht
  have hB0 : B≠0 := by intro h; rw [h,Complex.zero_re] at hB; linarith
  have hM : 0<M := inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))
  have hb : 0<2*M*‖B‖ := mul_pos (mul_pos (by norm_num) hM) (norm_pos_iff.mpr hB0)
  have hc : 0<Real.cos B.arg := by rw [Complex.cos_arg hB0]; exact div_pos hB (norm_pos_iff.mpr hB0)
  have hH := ((actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))).norm
  have hp : Continuous (fun x : ℂ => ‖1-x‖^2*‖P.eval x‖^(p:ℝ)) :=
    ((continuous_const.sub continuous_id).norm.pow 2).mul (P.continuous.norm.rpow_const (fun _ => Or.inr (by linarith [p.2])))
  have hp' : Tendsto (fun z => ‖1-periodicExp z‖^2*‖P.eval (periodicExp z)‖^(p:ℝ))
      (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (‖1-w‖^2*‖P.eval w‖^(p:ℝ))) :=
    hp.continuousAt.tendsto.comp (periodicExp_derivative t).continuousAt.continuousWithinAt
  have hR := hp'.div (hH.const_mul (2*M)) hb.ne'
  have he : ‖1-w‖^2*‖P.eval w‖^(p:ℝ)/(2*M*‖B‖)=Real.cos B.arg := by
    rw [Complex.cos_arg hB0,show B.re=toothWeight n p w from actual_toothBoundaryValue_re p (periodicExp_real_unit t),
      tooth_unit_chord_sq (periodicExp_real_unit t)]
    unfold toothWeight normalizedExtremalWeight
    change _=(1-w.re)*(‖P.eval w‖^(p:ℝ)/M)/‖B‖
    ring
  change Tendsto (fun z => toothHeightRatio n p (periodicExp z)) (𝓝[upperHalfPlane] (t:ℂ))
    (𝓝 (‖1-w‖^2*‖P.eval w‖^(p:ℝ)/(2*M*‖B‖))) at hR
  rw [he] at hR
  have hl := (Real.continuousAt_log hc.ne').tendsto.comp hR
  have hY : Tendsto (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) := continuous_const.mul Complex.continuous_im
    have H' : Tendsto (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 ((1+(n:ℝ)*p/2)*(t:ℂ).im)) := H.continuousAt.continuousWithinAt
    simpa using H'
  have hphi : Tendsto (fun z : ℂ => (actualToothMap n p z).im) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝 (Real.log (Real.cos B.arg))) := by
    have H := hY.add hl
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (actualToothMap_im' p hz).symm
  have h := Complex.continuous_im.continuousAt.tendsto.comp (actualToothMap_boundary_limit p ht)
  haveI : NeBot (𝓝[upperHalfPlane] (t:ℂ)) := by
    rw [←mem_closure_iff_nhdsWithin_neBot]
    have hS : ∀ r>0,∃ z∈upperHalfPlane,dist z (t:ℂ)<r := by
      intro r hr
      use (t:ℂ)+((r/2:ℝ):ℂ)*Complex.I
      constructor
      · change 0<((t:ℂ)+((r/2:ℝ):ℂ)*Complex.I).im; simp [Complex.add_im,Complex.mul_im,hr]
      · rw [dist_eq_norm,show (t:ℂ)+((r/2:ℝ):ℂ)*Complex.I-(t:ℂ)=((r/2:ℝ):ℂ)*Complex.I by ring,
          norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨z,hz,hzdist⟩ := hS r hr
    exact ⟨z,hz,by rwa [dist_comm]⟩
  exact tendsto_nhds_unique h hphi

theorem actual_tooth_boundary_arc {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    toothBoundaryMap n p t=
      ((toothCenter p (rootsBefore n p t)+toothBoundaryAngle n p t:ℝ):ℂ)+
      Complex.I*(Real.log (Real.cos (toothBoundaryAngle n p t)):ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re,actualToothBoundaryMap_re p ht]
  · simp [Complex.mul_im,actualToothBoundaryMap_im p ht]

end R552
