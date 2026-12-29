module
public import R532.ActualOscillationAmplitude
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualFresnelDamped (ε x:ℝ):ℂ:=
  Complex.exp (-((ε:ℂ)+Complex.I)*(x:ℂ)^2)

def actualFresnel (x:ℝ):ℂ:=actualFresnelDamped 0 x

def actualDampAmplitude (ε x:ℝ):ℂ:=(Real.exp (-ε*x^2):ℂ)

def actualDampAmplitudeD (ε x:ℝ):ℂ:=(-2*ε*x*Real.exp (-ε*x^2):ℝ)

theorem actualDampAmplitude_hasDeriv (ε x:ℝ):
    HasDerivAt (actualDampAmplitude ε) (actualDampAmplitudeD ε x) x:=by
  have H:=(((hasDerivAt_id x).pow 2).const_mul (-ε)).exp.ofReal_comp
  convert H using 1
  · funext y; rfl
  · unfold actualDampAmplitudeD; simp only [Pi.pow_apply,id_eq];push_cast;ring

theorem actualDampAmplitude_continuous (ε:ℝ):Continuous (actualDampAmplitude ε):=by
  unfold actualDampAmplitude
  fun_prop

theorem actualDampAmplitudeD_continuous (ε:ℝ):Continuous (actualDampAmplitudeD ε):=by
  unfold actualDampAmplitudeD
  fun_prop

theorem actualFresnelDamped_factor (ε x:ℝ):
    actualFresnelDamped ε x=actualDampAmplitude ε x*actualPhaseExp (fun y:ℝ=>-y^2) x:=by
  unfold actualFresnelDamped actualDampAmplitude actualPhaseExp
  rw [Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem actualFresnelDamped_norm {ε:ℝ}(hε:0≤ε)(x:ℝ):
    ‖actualFresnelDamped ε x‖≤1:=by
  rw [actualFresnelDamped_factor,norm_mul,actualPhaseExp_norm,mul_one]
  unfold actualDampAmplitude
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg _))

theorem actualFresnelDamped_even (ε x:ℝ):actualFresnelDamped ε (-x)=actualFresnelDamped ε x:=by
  unfold actualFresnelDamped
  rw [Complex.ofReal_neg,neg_sq]

/-- Uniform damped and undamped quadratic tails on the positive ray. -/
theorem actualFresnelDamped_interval_tail {ε R S:ℝ}(hε:0≤ε)(hR:0<R)(hRS:R≤S):
    ‖∫x in R..S,actualFresnelDamped ε x‖≤2/R:=by
  let f:ℝ→ℝ:=fun x=> -x^2
  let u:ℝ→ℝ:=fun x=> -2*x
  let du:ℝ→ℝ:=fun _=> -2
  have hf:Continuous f:=by unfold f;fun_prop
  have hu:Continuous u:=by unfold u;fun_prop
  have hdu:Continuous du:=continuous_const
  have hfD:∀x∈Icc R S,HasDerivAt f (u x) x:=by
    intro x hx
    convert ((hasDerivAt_id x).pow 2).neg using 1
    · funext y;rfl
    · unfold u;simp only [id_eq];ring
  have huD:∀x∈Icc R S,HasDerivAt u (du x) x:=by
    intro x hx
    simpa [u,du] using (hasDerivAt_id x).const_mul (-2:ℝ)
  have hL:∀x∈Icc R S,2*R≤|u x|:=by
    intro x hx
    have hX:0≤x:=hR.le.trans hx.1
    unfold u
    rw [abs_mul,abs_of_nonneg hX]
    norm_num
    linarith [hx.1]
  have hS:∀x∈Icc R S,du x≤0:=fun x hx=>by unfold du;norm_num
  have H:=actualOscillation_first_weighted hRS (mul_pos (by norm_num:0<(2:ℝ)) hR)
    f u du hf.continuousOn hu.continuousOn hdu.continuousOn hfD huD hL (Or.inr hS)
    (actualDampAmplitude ε) (actualDampAmplitudeD ε) (actualDampAmplitude_continuous ε).continuousOn
    (actualDampAmplitudeD_continuous ε).continuousOn (fun x hx=>actualDampAmplitude_hasDeriv ε x)
  have hEq:(∫x in R..S,‖actualDampAmplitudeD ε x‖)=Real.exp (-ε*R^2)-Real.exp (-ε*S^2):=by
    let g:ℝ→ℝ:=fun x=>Real.exp (-ε*x^2)
    let dg:ℝ→ℝ:=fun x=> -2*ε*x*g x
    have hgD(x:ℝ):HasDerivAt g (dg x) x:=by
      convert (((hasDerivAt_id x).pow 2).const_mul (-ε)).exp using 1
      · funext y;rfl
      · unfold dg g;simp only [Pi.pow_apply,id_eq];ring
    have hC:Continuous dg:=by unfold dg g;fun_prop
    have hFTC:∫x in R..S,dg x=g S-g R:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx=>hgD x) (hC.intervalIntegrable R S)
    have hEqu:(∫x in R..S,‖actualDampAmplitudeD ε x‖)=∫x in R..S,-dg x:=by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx':x∈Icc R S:=by simpa [uIcc_of_le hRS] using hx
      change ‖((-2*ε*x*Real.exp (-ε*x^2):ℝ):ℂ)‖=_
      rw [Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonpos (by
        have hX:=hR.le.trans hx'.1
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hX) (Real.exp_pos _).le)]
    rw [hEqu,intervalIntegral.integral_neg,hFTC]
    unfold g
    ring
  rw [hEq] at H
  have hN:‖actualDampAmplitude ε S‖=Real.exp (-ε*S^2):=by
    unfold actualDampAmplitude
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  rw [hN,show Real.exp (-ε*S^2)+(Real.exp (-ε*R^2)-Real.exp (-ε*S^2))=Real.exp (-ε*R^2) by ring] at H
  simp_rw [actualFresnelDamped_factor]
  refine H.trans ?_
  calc
    _≤(4/(2*R))*1:=mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg _))) (by positivity)
    _=_:=by ring

theorem actualFresnelDamped_ray_tail {ε R:ℝ}(hε:0<ε)(hR:0<R):
    ‖∫x in Ioi R,actualFresnelDamped ε x‖≤2/R:=by
  have hI:Integrable (actualFresnelDamped ε) volume:=by
    exact integrable_cexp_neg_mul_sq (show 0<((ε:ℂ)+Complex.I).re by simpa using hε)
  have hT:=intervalIntegral_tendsto_integral_Ioi R hI.integrableOn
    (tendsto_id: Tendsto id atTop (atTop:Filter ℝ))
  apply le_of_tendsto hT.norm
  filter_upwards [eventually_ge_atTop R] with S hRS
  exact actualFresnelDamped_interval_tail hε.le hR hRS

theorem actualFresnelDamped_full_tail {ε R:ℝ}(hε:0<ε)(hR:0<R):
    ‖(∫x:ℝ,actualFresnelDamped ε x)-(∫x in -R..R,actualFresnelDamped ε x)‖≤4/R:=by
  let g:=actualFresnelDamped ε
  have hI:Integrable g volume:=integrable_cexp_neg_mul_sq (show 0<((ε:ℂ)+Complex.I).re by simpa using hε)
  have hR' : -R≤R:=by linarith
  have hA:(∫x in Ioc (-R) R,g x)=∫x in -R..R,g x:=(intervalIntegral.integral_of_le hR').symm
  have hC:(Ioc (-R) R)ᶜ=Iic (-R)∪Ioi R:=by
    ext x
    change ¬(-R<x∧x≤R)↔x≤-R∨R<x
    push_neg
    by_cases h:-R<x
    · simp [h,not_le_of_gt h]
    · simp [h,not_lt.mp h]
  have hD:Disjoint (Iic (-R)) (Ioi R):=by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x≤-R at hx
    change R<x at hy
    linarith
  have hSplit:(∫x,g x)-(∫x in -R..R,g x)=(∫x in Iic (-R),g x)+(∫x in Ioi R,g x):=by
    rw [←hA,←integral_add_compl measurableSet_Ioc hI,hC,
      setIntegral_union hD measurableSet_Ioi hI.integrableOn hI.integrableOn,add_sub_cancel_left]
  have hNeg:(∫x in Iic (-R),g x)=∫x in Ioi R,g x:=by
    rw [←integral_comp_neg_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>actualFresnelDamped_even ε x
  change ‖(∫x,g x)-(∫x in -R..R,g x)‖≤_
  rw [hSplit,hNeg]
  exact (norm_add_le _ _).trans ((add_le_add (actualFresnelDamped_ray_tail hε hR) (actualFresnelDamped_ray_tail hε hR)).trans_eq (by ring))

end
end R532
