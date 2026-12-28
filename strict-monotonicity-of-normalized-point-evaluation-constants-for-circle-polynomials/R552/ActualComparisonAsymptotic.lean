module
public import R552.ActualUniformImagSign
public import R552.ActualToothMapProper
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_periodicExp_norm (z : ℂ) : ‖periodicExp z‖=Real.exp (-z.im) := by
  simp [periodicExp,Complex.norm_exp,Complex.mul_re]

theorem actual_periodicExp_at_upper {X : Type*} {l : Filter X} {u : X→ℂ}
    (hu : Tendsto (fun x=>(u x).im) l atTop) :
    Tendsto (fun x=>periodicExp (u x)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [actual_periodicExp_norm]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)

def actualToothCorrection (n : ℕ) (p : StrictExponent) (w : ℂ) : ℂ :=
    Complex.I*(2*Complex.log (1-w)+
      (p:ℝ)*(∑ s∈(extremalPolynomial n p).roots.toFinset,Complex.log (1-w/s))-
      Complex.log (diskToothHerglotz n p w))-Complex.I*(Real.log (toothNormalization n p):ℂ)

def uniformToothCorrection (p : ℝ) (w : ℂ) : ℂ :=
    (uniformOffset p:ℝ)+Complex.I*((p:ℂ)*Complex.log (1-w)-Complex.log (uniformHerglotz p w)-(p*Real.log 2:ℝ))

theorem actualToothMap_eq_correction (n : ℕ) (p : StrictExponent) (z : ℂ) :
    actualToothMap n p z=(toothSlope n p:ℝ)*z+actualToothCorrection n p (periodicExp z) := by
  unfold actualToothMap periodicToothPrimitive periodicRootLog toothSlope actualToothCorrection
  simp only [div_one]; ring

theorem uniformToothMap_eq_correction (p : ℝ) (z : ℂ) :
    uniformToothMap p z=(uniformSlope p:ℝ)*z+uniformToothCorrection p (periodicExp z) := by
  unfold uniformToothMap periodicRootLog uniformToothCorrection uniformSlope uniformOffset
  simp only [div_one]; ring

theorem actualToothCorrection_continuousAt_zero {n : ℕ} (p : StrictExponent) :
    ContinuousAt (actualToothCorrection n p) 0 := by
  have hlog (s : ℂ) : ContinuousAt (fun w : ℂ=>Complex.log (1-w/s)) 0 := by
    have h : ContinuousAt (fun w : ℂ=>1-w/s) 0 := continuousAt_const.sub (continuousAt_id.div_const _)
    exact (Complex.hasDerivAt_log (show 1-(0:ℂ)/s∈Complex.slitPlane from by simp)).continuousAt.comp (f:=fun w : ℂ=>1-w/s) h
  have hH : ContinuousAt (diskToothHerglotz n p) 0 := (diskToothHerglotz_hasDerivAt p (w:=0) (by norm_num)).continuousAt
  have hH0 : 0<(diskToothHerglotz n p 0).re := by simpa [diskToothG,Complex.mul_im] using diskToothG_positive_im p (w:=0) (by norm_num)
  have hHl := (Complex.hasDerivAt_log (Or.inl hH0)).continuousAt.comp hH
  have hs := finite_sum_continuousAt (S:=(extremalPolynomial n p).roots.toFinset) (f:=fun s w=>Complex.log (1-w/s)) (fun s _=>hlog s)
  have h1 : ContinuousAt (fun w : ℂ=>Complex.log (1-w)) 0 := by simpa only [div_one] using hlog 1
  unfold actualToothCorrection
  exact (continuousAt_const.mul (((continuousAt_const.mul h1).add (continuousAt_const.mul hs)).sub hHl)).sub continuousAt_const

theorem uniformToothCorrection_continuousAt_zero {p : ℝ} (hp : 1<p) :
    ContinuousAt (uniformToothCorrection p) 0 := by
  have h1 : ContinuousAt (fun w : ℂ=>Complex.log (1-w)) 0 :=
    (Complex.hasDerivAt_log (show 1-(0:ℂ)∈Complex.slitPlane from by simp)).continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have hH := (uniformHerglotz_hasDerivAt (by linarith : 0<p) (w:=0) (by norm_num)).continuousAt
  have hH0 : 0<(uniformHerglotz p 0).re := uniformHerglotz_positive_re (by linarith) (by norm_num)
  have hHl := (Complex.hasDerivAt_log (Or.inl hH0)).continuousAt.comp hH
  unfold uniformToothCorrection
  exact continuousAt_const.add (continuousAt_const.mul (((continuousAt_const.mul h1).sub hHl).sub continuousAt_const))

theorem actualToothHerglotz_zero {n : ℕ} (p : StrictExponent) :
    diskToothHerglotz n p 0=(∫ t : CirclePoint,toothWeight n p (AddCircle.toCircle t:ℂ) ∂circleProbability:ℝ) := by
  rw [toothWeight_haar_eq]
  have he (t : CirclePoint) : toothKernel 0 (AddCircle.toCircle t:ℂ)*(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)=(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ) := by
    simp [toothKernel,Circle.coe_ne_zero]
  simp_rw [he]
  rw [integral_complex_ofReal]

theorem actualToothCorrection_zero_re {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    (actualToothCorrection n p 0).re=0 := by
  have hm := actual_toothWeight_mass hn p
  have hs : 0<(∫ t : CirclePoint,toothWeight n p (AddCircle.toCircle t:ℂ) ∂circleProbability) := by
    have h := toothSlope_pos n p
    change toothSlope n p*(∫ t : CirclePoint,toothWeight n p (AddCircle.toCircle t:ℂ) ∂circleProbability)=1 at hm
    rw [show (∫ t : CirclePoint,toothWeight n p (AddCircle.toCircle t:ℂ) ∂circleProbability)=1/toothSlope n p from (eq_div_iff h.ne').mpr (by rwa [mul_comm])]
    positivity
  unfold actualToothCorrection
  rw [actualToothHerglotz_zero,←Complex.ofReal_log hs.le]
  simp [Complex.mul_re,Complex.mul_im]

theorem uniformToothCorrection_zero {p : ℝ} (hp : 1<p) :
    uniformToothCorrection p 0=(uniformOffset p:ℝ)-Complex.I*(uniformD p:ℝ) := by
  unfold uniformToothCorrection uniformD
  rw [uniformHerglotz_zero,←Complex.ofReal_log (uniformMoment_positive (by linarith : 0<p)).le,
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (uniformMoment_positive (by linarith : 0<p)).ne',
    Real.log_rpow (by norm_num : (0:ℝ)<2)]
  simp only [sub_zero,Complex.log_one,mul_zero,zero_sub]
  push_cast
  ring

theorem actualToothMap_upper_real_asymptotic {X : Type*} {l : Filter X} {u : X→ℂ} {n : ℕ}
    (hn : 0<n) (p : StrictExponent) (hu : Tendsto (fun x=>(u x).im) l atTop) :
    Tendsto (fun x=>(actualToothMap n p (u x)).re-toothSlope n p*(u x).re) l (𝓝 0) := by
  have H := Complex.continuous_re.tendsto _ |>.comp ((actualToothCorrection_continuousAt_zero (n:=n) p).tendsto.comp (actual_periodicExp_at_upper hu))
  rw [actualToothCorrection_zero_re hn p] at H
  apply H.congr'
  filter_upwards with x
  rw [actualToothMap_eq_correction]
  simp [Complex.add_re,Complex.mul_re]

theorem uniformToothMap_upper_real_asymptotic {X : Type*} {l : Filter X} {u : X→ℂ}
    {p : ℝ} (hp : 1<p) (hu : Tendsto (fun x=>(u x).im) l atTop) :
    Tendsto (fun x=>(uniformToothMap p (u x)).re-uniformSlope p*(u x).re) l (𝓝 (uniformOffset p)) := by
  have H := Complex.continuous_re.tendsto _ |>.comp ((uniformToothCorrection_continuousAt_zero hp).tendsto.comp (actual_periodicExp_at_upper hu))
  rw [uniformToothCorrection_zero hp] at H
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,zero_mul,mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards with x
  rw [uniformToothMap_eq_correction]
  simp [Complex.add_re,Complex.mul_re]

end R552
