module
public import R552.ActualSmallComparisonFullL
public import R552.ActualSmallSupportMinimum
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallComparison_actual_midline {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) (hr : z.re=Real.pi) :
    (actualToothMap n p z).re=toothPeriod n p/2 := by
  have H := actualToothMap_mid_reflect (n:=n) p hz
  have he : ((2*Real.pi:ℝ):ℂ)-conj z=z := by apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,hr] <;> ring
  rw [he] at H
  have HH := congrArg Complex.re H
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at HH
  linarith

theorem smallComparison_actual_half_range {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) (h0 : 0<z.re) (h1 : z.re<Real.pi) :
    0<(actualToothMap n p z).re ∧ (actualToothMap n p z).re<toothPeriod n p/2 := by
  have hy : 0<z.im := hz
  have hM := actual_toothMap_horizontal_strictMono hn p hy
  have hL := actualToothMap_axis (n:=n) p hy
  have he : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have H0 := hM h0
  have H1 := hM h1
  dsimp only at H0 H1
  rw [he] at H0 H1
  simp only [Complex.ofReal_zero,zero_add] at H0
  rw [hL] at H0
  have H := smallComparison_actual_midline (n:=n) p (z:=(Real.pi:ℂ)+(z.im:ℂ)*Complex.I)
    (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,hy]) (by simp [Complex.add_re,Complex.mul_re])
  exact ⟨H0,H1.trans_eq H⟩

theorem smallComparison_L_mid_reflect {n : ℕ} (p : StrictExponent)
    {z : ℂ} (hz : z∈upperHalfPlane)
    (hdom : actualToothMap n p z∈uniformToothDomain (p:ℝ)) :
    actualComparisonL n p ((2*Real.pi:ℝ)-conj z)=((n+1:ℝ):ℂ)-conj (actualComparisonL n p z) := by
  let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hu := uniformToothInverse_right p.2 hdom
  let v := (((n+1:ℝ)*(2*Real.pi):ℝ):ℂ)-conj u
  have hv : v∈upperHalfPlane := by
    have H : 0<u.im := hu.1
    simpa [v,upperHalfPlane,Complex.sub_im] using H
  have h := uniformToothMap_mid_reflect (n:=n) p.2 hu.1
  rw [hu.2] at h
  have he : 2*uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)=toothPeriod n p := by
    unfold uniformOffset uniformPeriod; rw [actual_toothPeriod_eq]; ring
  rw [he,←actualToothMap_mid_reflect p hz] at h
  have hh := uniformToothInverse_left p.2 hv
  rw [show uniformToothMap (p:ℝ) v=actualToothMap n p ((2*Real.pi:ℝ)-conj z) from h] at hh
  unfold actualComparisonL
  rw [hh]
  change v/(2*Real.pi:ℝ)=((n+1:ℝ):ℂ)-conj (u/(2*Real.pi:ℝ))
  unfold v
  rw [map_div₀,Complex.conj_ofReal]
  push_cast
  field_simp [Real.pi_ne_zero,show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]

theorem smallComparison_offset_half_lt {n : ℕ} (p : StrictExponent) :
    uniformOffset (p:ℝ)<toothPeriod n p/2 := by
  unfold uniformOffset
  rw [actual_toothPeriod_eq]
  have hp : 0<(p:ℝ) := by linarith [p.2]
  nlinarith [show 0≤Real.pi*n*(p:ℝ) by positivity,show 0<Real.pi*(p:ℝ) by positivity]

theorem smallComparison_L_midline {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hz : z∈upperHalfPlane) (hr : z.re=Real.pi) :
    (actualComparisonL n p z).re=(n+1:ℝ)/2 := by
  have hT := smallComparison_actual_midline (n:=n) p hz hr
  have hOff := smallComparison_offset_half_lt (n:=n) p
  have hdom := smallComparison_local_domain hn p hp hz (by linarith) (by linarith)
  have h := smallComparison_L_mid_reflect (n:=n) p hz hdom
  have he : ((2*Real.pi:ℝ):ℂ)-conj z=z := by apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,hr] <;> ring
  rw [he] at h
  have H := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at H
  linarith

theorem smallComparison_uniform_inverse_seam (p : StrictExponent) {w : ℂ}
    (hw : w∈uniformToothDomain (p:ℝ)) (hR : w.re=uniformOffset (p:ℝ)) :
    (uniformToothInverse (p:ℝ) p.2 w).re=0 := by
  let U := uniformToothInverse (p:ℝ) p.2 w
  have hU := uniformToothInverse_right p.2 hw
  have hy : 0<U.im := hU.1
  have h := uniformToothMap_channels p.2 0 hy
  simp only [Int.cast_zero,zero_mul,Complex.ofReal_zero,zero_add,add_zero] at h
  have H := uniformToothMap_horizontal_strictMono p.2 hy
  apply H.injective
  dsimp only
  have he : (U.re:ℂ)+(U.im:ℂ)*Complex.I=U := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [he,hU.2,hR]
  simpa only [Complex.ofReal_zero,zero_add] using h.symm

def smallComparisonPhysicalR (p : StrictExponent) (w : ℂ) : ℝ :=
  uniformOffset (p:ℝ)+(p:ℝ)/2*(uniformToothInverse (p:ℝ) p.2 w).re-w.re

theorem smallComparisonPhysicalR_seam (p : StrictExponent) {w : ℂ}
    (hw : w∈uniformToothDomain (p:ℝ)) (hr : w.re=uniformOffset (p:ℝ)) :
    smallComparisonPhysicalR p w=0 := by
  unfold smallComparisonPhysicalR
  rw [smallComparison_uniform_inverse_seam p hw hr,hr]
  ring

theorem smallComparisonPhysicalR_seam_deriv (p : StrictExponent) {w : ℂ}
    (hw : w∈uniformToothDomain (p:ℝ)) (hr : w.re=uniformOffset (p:ℝ)) :
    (p:ℝ)/2*(deriv (uniformToothInverse (p:ℝ) p.2) w).re-1<0 := by
  let U := uniformToothInverse (p:ℝ) p.2 w
  have hU := uniformToothInverse_right p.2 hw
  have hη : 0<U.im/(2*Real.pi) := div_pos hU.1 (by positivity)
  have he : U=(((2*Real.pi*(U.im/(2*Real.pi)):ℝ):ℂ))*Complex.I := by
    have hi : 2*Real.pi*(U.im/(2*Real.pi))=U.im := by field_simp [Real.pi_ne_zero]
    rw [hi]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,smallComparison_uniform_inverse_seam p hw hr,U]
  have H := uniformHerglotz_height (p:=p) (by linarith [p.2] : 0<(p:ℝ)) hη
  have hR := actual_uniformHeightR_range (p:=p) (by linarith [p.2] : 0<(p:ℝ)) hη
  rw [(uniformToothInverse_derivative p.2 hw).deriv]
  change (p:ℝ)/2*(uniformHerglotz (p:ℝ) (periodicExp U)/uniformForcing (p:ℝ)).re-1<0
  rw [he,H]
  unfold uniformForcing
  rw [←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re]
  have hm := uniformMoment_positive (p:=p) (by linarith [p.2] : 0<(p:ℝ))
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  have hEq : (p:ℝ)/2*(uniformMoment (p:ℝ)*uniformHeightR (p:ℝ) (U.im/(2*Real.pi))/
      ((p:ℝ)/2*uniformMoment (p:ℝ)))=uniformHeightR (p:ℝ) (U.im/(2*Real.pi)) := by
    field_simp [hm.ne',hp0.ne']
  rw [hEq]
  linarith [hR.2]

theorem smallComparisonPhysicalR_local_nonpos (p : StrictExponent) {w : ℂ}
    (hw : w∈uniformToothDomain (p:ℝ)) (hr : w.re=uniformOffset (p:ℝ)) :
    ∀ᶠ v in 𝓝 w, uniformOffset (p:ℝ)≤v.re→smallComparisonPhysicalR p v≤0 := by
  have hD := uniformToothInverse_analytic p.2 w hw
  have hDc : ContinuousAt (fun v:ℂ=>(p:ℝ)/2*(deriv (uniformToothInverse (p:ℝ) p.2) v).re-1) w :=
    (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hD.deriv.continuousAt)).sub continuousAt_const
  obtain ⟨r,hr0,hBall⟩ := Metric.mem_nhds_iff.mp
    ((hDc.tendsto.eventually (Iio_mem_nhds (smallComparisonPhysicalR_seam_deriv p hw hr))).and
      (uniformToothDomain_open p.2 |>.mem_nhds hw))
  filter_upwards [Metric.ball_mem_nhds w (show 0<r/3 by positivity)] with v hv hvR
  let f (x : ℝ) := smallComparisonPhysicalR p ((x:ℂ)+(v.im:ℂ)*Complex.I)
  have hnear (x : ℝ) (hx : x∈Icc (uniformOffset (p:ℝ)) v.re) :
      (x:ℂ)+(v.im:ℂ)*Complex.I∈Metric.ball w r := by
    have hvd := Metric.mem_ball.mp hv
    rw [dist_eq_norm] at hvd
    have hre := Complex.abs_re_le_norm (v-w)
    have him := Complex.abs_im_le_norm (v-w)
    have hX : |x-w.re|<r/3 := by
      rw [Complex.sub_re,hr] at hre
      rw [hr,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hvb := (le_abs_self (v.re-uniformOffset (p:ℝ))).trans_lt (hre.trans_lt hvd)
      linarith [hx.2]
    have hY : |v.im-w.im|<r/3 := by simpa [Complex.sub_im] using him.trans_lt hvd
    rw [Metric.mem_ball,dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
    linarith
  have hderiv (x : ℝ) (hx : x∈Icc (uniformOffset (p:ℝ)) v.re) :
      HasDerivAt f ((p:ℝ)/2*(deriv (uniformToothInverse (p:ℝ) p.2) ((x:ℂ)+(v.im:ℂ)*Complex.I)).re-1) x := by
    have hdom := (hBall (hnear x hx)).2
    have hU := (uniformToothInverse_derivative p.2 hdom).differentiableAt.hasDerivAt
    have h := (hU.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.add_const ((v.im:ℂ)*Complex.I))
    have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
      Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.ofReal_one,one_mul,mul_one] at H
    unfold f smallComparisonPhysicalR
    have H' := ((H.const_mul ((p:ℝ)/2)).const_add (uniformOffset (p:ℝ))).sub ((hasDerivAt_id x))
    apply H'.congr_of_eventuallyEq
    filter_upwards with y
    simp [Pi.sub_apply,Complex.add_re,Complex.mul_re]
  have hM : AntitoneOn f (Icc (uniformOffset (p:ℝ)) v.re) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; have hx' : x∈Icc (uniformOffset (p:ℝ)) v.re := interior_subset hx
      rw [(hderiv x hx').deriv]
      exact (hBall (hnear x hx')).1.le
  have H := hM ⟨le_rfl,hvR⟩ ⟨hvR,le_rfl⟩ hvR
  have h0 := smallComparisonPhysicalR_seam p (hBall (hnear _ ⟨le_rfl,hvR⟩)).2
    (by simp [Complex.add_re,Complex.mul_re])
  have he : (v.re:ℂ)+(v.im:ℂ)*Complex.I=v := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  unfold f at H
  rw [he,h0] at H
  exact H

end R552
