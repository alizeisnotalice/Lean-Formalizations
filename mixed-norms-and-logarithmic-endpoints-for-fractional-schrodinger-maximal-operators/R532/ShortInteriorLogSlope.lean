module
public import R532.ShortInteriorMultiplier
public import R532.Gliding.AmplitudeDeriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLog (x:ℝ):ℝ:=actualLogLevel 1 x

def shortInteriorLogSlope (x:ℝ):ℝ:=x*deriv shortInteriorLog x/shortInteriorLog x

theorem shortInteriorLog_pos (x:ℝ):0<shortInteriorLog x:=actualLogLevel_pos 1 x

theorem shortInteriorLog_smooth:ContDiff ℝ ∞ shortInteriorLog:=actualLogLevel_smooth 1

theorem shortInteriorLog_deriv (x:ℝ):
    deriv shortInteriorLog x=x/(actualJapanese x*(Real.exp 1+actualJapanese x)):=by
  unfold shortInteriorLog
  change deriv (actualLogLevel (0+1)) x=_
  rw [(glideLogLevel_derivative 0 x).deriv]
  change deriv actualJapanese x/(Real.exp 1+actualJapanese x)=_
  rw [(glideJapanese_derivative x).deriv,div_div]

theorem shortInteriorLog_deriv_pos {x:ℝ}(hx:0<x):0<deriv shortInteriorLog x:=by
  rw [shortInteriorLog_deriv]
  positivity [actualJapanese_ge_one x]

theorem shortInteriorLog_deriv_mul_le {x:ℝ}(hx:0<x):x*deriv shortInteriorLog x≤1:=by
  rw [shortInteriorLog_deriv,←mul_div_assoc,div_le_one (by positivity [actualJapanese_ge_one x])]
  have hJ:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hJ2:(actualJapanese x)^2=1+x^2:=Real.sq_sqrt (by positivity)
  nlinarith [mul_nonneg hJ.le (Real.exp_nonneg 1)]

theorem shortInteriorLog_deriv2 {x:ℝ}(hx:0<x):
    deriv (deriv shortInteriorLog) x=deriv shortInteriorLog x*
      (x⁻¹-x/(actualJapanese x)^2-deriv shortInteriorLog x):=by
  let J:=actualJapanese
  let E:=Real.exp 1+J x
  have hJ:0<J x:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hE:0<E:=by unfold E;positivity
  rw [show deriv shortInteriorLog=(fun y=>y/(J y*(Real.exp 1+J y))) by funext y;exact shortInteriorLog_deriv y]
  have hD:=glideJapanese_derivative x
  have H:=((hasDerivAt_id x).div (hD.mul (hD.const_add (Real.exp 1))) (show J x*E≠0 from mul_ne_zero hJ.ne' hE.ne')).deriv
  change deriv (fun y=>y/(J y*(Real.exp 1+J y))) x=_ at H
  rw [H]
  change (1*(J x*E)-x*(x/J x*E+J x*(x/J x)))/(J x*E)^2=
    (x/(J x*E))*(x⁻¹-x/(J x)^2-x/(J x*E))
  field_simp [hx.ne',hJ.ne',hE.ne']
  <;> ring

theorem shortInteriorLog_deriv2_bound {x:ℝ}(hx:0<x):
    x*|deriv (deriv shortInteriorLog) x|≤3*deriv shortInteriorLog x:=by
  have hD:=shortInteriorLog_deriv_pos hx
  have hB:=shortInteriorLog_deriv_mul_le hx
  have hJ:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hJ2:(actualJapanese x)^2=1+x^2:=Real.sq_sqrt (by positivity)
  have hB2:x/(actualJapanese x)^2≤1/x:=by
    apply (div_le_div_iff₀ (by positivity) hx).2
    nlinarith
  have hB3:deriv shortInteriorLog x≤1/x:=(le_div_iff₀ hx).2 (by linarith only [hB,show deriv shortInteriorLog x*x=x*deriv shortInteriorLog x by ring])
  have H: |x⁻¹-x/(actualJapanese x)^2-deriv shortInteriorLog x|≤3/x:=by
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_of_nonneg (inv_nonneg.mpr hx.le),abs_of_nonneg (by positivity:x/(actualJapanese x)^2≥0),abs_of_nonneg hD.le]
    rw [one_div] at hB2 hB3
    simp only [div_eq_mul_inv] at hB2 ⊢
    linarith
  rw [shortInteriorLog_deriv2 hx,abs_mul,abs_of_pos hD]
  calc
    _≤x*(deriv shortInteriorLog x*(3/x)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hD.le) hx.le
    _=_:=by field_simp

theorem shortInteriorLogSlope_bounds {x:ℝ}(hx:0<x):
    0<shortInteriorLogSlope x ∧ shortInteriorLogSlope x≤1/shortInteriorLog x:=by
  unfold shortInteriorLogSlope
  exact ⟨by positivity [shortInteriorLog_deriv_pos hx,shortInteriorLog_pos x],div_le_div_of_nonneg_right (shortInteriorLog_deriv_mul_le hx) (shortInteriorLog_pos x).le⟩

theorem shortInteriorLogSlope_le_one {x:ℝ}(hx:0<x):shortInteriorLogSlope x≤1:=
  (shortInteriorLogSlope_bounds hx).2.trans (div_le_one (shortInteriorLog_pos x) |>.2 (actualLogLevel_ge_one 1 x))

theorem shortInteriorLogSlope_smooth:ContDiff ℝ ∞ shortInteriorLogSlope:=by
  unfold shortInteriorLogSlope
  exact (contDiff_id.mul shortInteriorLog_smooth.deriv').div shortInteriorLog_smooth (fun x=>(shortInteriorLog_pos x).ne')

theorem shortInteriorLogSlope_deriv (x:ℝ):
    x*deriv shortInteriorLogSlope x=shortInteriorLogSlope x+
      x^2*deriv (deriv shortInteriorLog) x/shortInteriorLog x-(shortInteriorLogSlope x)^2:=by
  let L:=shortInteriorLog
  have hL:0<L x:=shortInteriorLog_pos x
  have hD:HasDerivAt L (deriv L x) x:=(shortInteriorLog_smooth.differentiable (by norm_num) x).hasDerivAt
  have hLs:ContDiff ℝ ∞ L:=shortInteriorLog_smooth
  have hLD:ContDiff ℝ ∞ (deriv L):=hLs.deriv'
  have hD':HasDerivAt (deriv L) (deriv (deriv L) x) x:=(hLD.differentiable (by norm_num) x).hasDerivAt
  have H:=(((hasDerivAt_id x).mul hD').div hD hL.ne').deriv
  unfold shortInteriorLogSlope
  change x*deriv (fun y=>y*deriv L y/L y) x=_
  change deriv (fun y=>y*deriv L y/L y) x=_ at H
  rw [H]
  simp only [id_eq,Pi.mul_apply]
  change x*(((1*deriv L x+x*deriv (deriv L) x)*L x-(x*deriv L x)*deriv L x)/(L x)^2)=x*deriv L x/L x+x^2*deriv (deriv L) x/L x-(x*deriv L x/L x)^2
  field_simp [hL.ne'] <;> ring

theorem shortInteriorLogSlope_deriv_bound {x:ℝ}(hx:0<x):
    x*|deriv shortInteriorLogSlope x|≤5*shortInteriorLogSlope x:=by
  have hP:=shortInteriorLogSlope_bounds hx
  have hP1:=shortInteriorLogSlope_le_one hx
  have hL:=shortInteriorLog_pos x
  have hB:=shortInteriorLog_deriv2_bound hx
  calc
    _=|x*deriv shortInteriorLogSlope x|:=by rw [abs_mul,abs_of_pos hx]
    _≤_:=by
      rw [shortInteriorLogSlope_deriv]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_of_pos hP.1,abs_of_nonneg (sq_nonneg (shortInteriorLogSlope x)),abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos hL]
      have hT:x^2*|deriv (deriv shortInteriorLog) x|/shortInteriorLog x≤3*shortInteriorLogSlope x:=by
        unfold shortInteriorLogSlope
        apply (div_le_iff₀ hL).2
        have H:=mul_le_mul_of_nonneg_left hB hx.le
        field_simp
        nlinarith
      have hP2:shortInteriorLogSlope x^2≤shortInteriorLogSlope x:=by nlinarith [mul_le_mul_of_nonneg_left hP1 hP.1.le]
      linarith

end
end R532
