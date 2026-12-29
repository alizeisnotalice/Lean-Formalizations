module
public import R532.ActualGammaOscillatoryTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualGammaOscConstant (s:ℝ):ℂ:=Complex.I^((1-s:ℝ):ℂ)*(Real.Gamma (1-s):ℂ)

theorem actualGammaDamped_global_limit {s:ℝ}(hs:0<s)(hs1:s<1):
    Tendsto (fun n=>actualGammaLaplace (-s) ((actualFresnelEps n:ℂ)-Complex.I)) atTop
      (𝓝 (actualGammaOscConstant s)):=by
  have H(n:ℕ):actualGammaLaplace (-s) ((actualFresnelEps n:ℂ)-Complex.I)=
      (1/((actualFresnelEps n:ℂ)-Complex.I))^((1-s:ℝ):ℂ)*(Real.Gamma (1-s):ℂ):=by
    rw [actualGammaLaplace_identity (by linarith) (show 0<((actualFresnelEps n:ℂ)-Complex.I).re by
      simpa using actualFresnelEps_pos n),show -s+1=1-s by ring]
  simp_rw [H,actualGammaOscConstant]
  have hT:Tendsto (fun n=>(actualFresnelEps n:ℂ)-Complex.I) atTop (𝓝 (-Complex.I)):=by
    have HE:Tendsto (fun n=>(actualFresnelEps n:ℂ)) atTop (𝓝 (0:ℂ)):=
      Complex.continuous_ofReal.continuousAt.tendsto.comp actualFresnelEps_tendsto
    simpa using HE.sub (tendsto_const_nhds (x:=Complex.I))
  have hInv:Tendsto (fun n=>1/((actualFresnelEps n:ℂ)-Complex.I)) atTop (𝓝 Complex.I):=by
    simpa only [one_div,inv_neg,Complex.inv_I,neg_neg] using hT.inv₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hSlit:Complex.I∈Complex.slitPlane:=Or.inr (by simp)
  exact ((continuousAt_cpow_const (b:=((1-s:ℝ):ℂ)) hSlit).tendsto.comp hInv).mul_const _

theorem actualGammaDamped_local_limit {s R:ℝ}(hs:0<s)(hs1:s<1)(hR:0<R):
    Tendsto (fun n=>∫x in 0..R,actualGammaLaplaceIntegrand (-s) ((actualFresnelEps n:ℂ)-Complex.I) x)
      atTop (𝓝 (∫x in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) x)):=by
  let ν:=volume.restrict (Ioc 0 R)
  simp_rw [intervalIntegral.integral_of_le hR.le]
  apply tendsto_integral_of_dominated_convergence (fun x:ℝ=>x^(-s))
  · intro n
    exact (actualGammaLaplaceIntegrand_measurable _ _).aestronglyMeasurable
  · have H:=intervalIntegral.intervalIntegrable_rpow' (r:= -s) (a:=0) (b:=R) (by linarith : -1< -s)
    exact H.1
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx0:0<x:=hx.1
    rw [actualGammaLaplaceIntegrand_norm (-s) _ hx0]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0≤((actualFresnelEps n:ℂ)-Complex.I).re by
        simpa using (actualFresnelEps_pos n).le)) hx0.le)) (Real.rpow_nonneg hx0.le _)).trans_eq (mul_one _)
  · apply ae_of_all
    intro x
    have H:Continuous (fun ε:ℝ=>actualGammaLaplaceIntegrand (-s) ((ε:ℂ)-Complex.I) x):=by unfold actualGammaLaplaceIntegrand;fun_prop
    have hT:=H.continuousAt.tendsto.comp actualFresnelEps_tendsto
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_sub] using hT

theorem actualGammaDamped_truncated_error {s R:ℝ}(hs:0<s)(hs1:s<1)(hR:0<R):
    ‖actualGammaOscConstant s-(∫x in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) x)‖≤4*R^(-s):=by
  have H: Tendsto (fun n=>actualGammaLaplace (-s) ((actualFresnelEps n:ℂ)-Complex.I)-
      (∫x in 0..R,actualGammaLaplaceIntegrand (-s) ((actualFresnelEps n:ℂ)-Complex.I) x))
      atTop (𝓝 (actualGammaOscConstant s-(∫x in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) x))):=
    (actualGammaDamped_global_limit hs hs1).sub (actualGammaDamped_local_limit hs hs1 hR)
  apply le_of_tendsto H.norm
  apply Eventually.of_forall
  intro n
  let g:=actualGammaLaplaceIntegrand (-s) ((actualFresnelEps n:ℂ)-Complex.I)
  have hI:IntegrableOn g (Ioi 0):=actualGammaLaplaceIntegrand_integrable (by linarith)
    (by simpa using actualFresnelEps_pos n)
  have hUnion:(Ioc (0:ℝ) R)∪Ioi R=Ioi 0:=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h1,h2⟩|h)
      · exact h1
      · exact hR.trans h
    · intro h
      by_cases h':x≤R
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  have hDis:Disjoint (Ioc (0:ℝ) R) (Ioi R):=Set.disjoint_left.mpr fun x hx hy=>not_lt_of_ge hx.2 hy
  have hI1:IntegrableOn g (Ioc 0 R):=hI.mono_set Ioc_subset_Ioi_self
  have hI2:IntegrableOn g (Ioi R):=hI.mono_set (Ioi_subset_Ioi hR.le)
  change ‖(∫x in Ioi (0:ℝ),g x)-(∫x in 0..R,g x)‖≤_
  rw [←hUnion,setIntegral_union hDis measurableSet_Ioi hI1 hI2,
    intervalIntegral.integral_of_le hR.le,add_sub_cancel_left]
  exact actualGammaDamp_ray_tail hs hs1 (actualFresnelEps_pos n) hR

theorem actualGammaOscillatory_limit {s:ℝ}(hs:0<s)(hs1:s<1):
    Tendsto (fun R:ℝ=>∫x in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) x)
      atTop (𝓝 (actualGammaOscConstant s)):=by
  have H:Tendsto (fun R:ℝ=>4*R^(-s)) atTop (𝓝 0):=by
    simpa using (tendsto_rpow_neg_atTop hs).const_mul 4
  rw [Metric.tendsto_atTop] at H ⊢
  intro e he
  obtain ⟨T,hT⟩:=H e he
  refine ⟨max 1 T,fun R hR=>?_⟩
  have hR0:0<R:=zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hTR:T≤R:=(le_max_right _ _).trans hR
  rw [dist_comm,dist_eq_norm]
  have HE:=hT R hTR
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR0.le _))] at HE
  exact (actualGammaDamped_truncated_error hs hs1 hR0).trans_lt HE

theorem actualGammaOscConstant_real (s:ℝ):
    (actualGammaOscConstant s).re=Real.Gamma (1-s)*Real.sin (Real.pi*s/2):=by
  unfold actualGammaOscConstant
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have H:(Real.pi:ℂ)/2*Complex.I*((1-s:ℝ):ℂ)=((Real.pi/2-Real.pi*s/2:ℝ):ℂ)*Complex.I:=by
    push_cast;ring
  rw [H,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two_sub,mul_comm]

/-- True cosine Gamma integral in the original Bessel coefficient, with
improper convergence rather than an absolutely integrable fiction. -/
theorem actual_bessel_cosine_coefficient {s:ℝ}(hs:0<s)(hs1:s<1):
    Tendsto (fun R:ℝ=>∫x in 0..R,x^(-s)*Real.cos x) atTop
      (𝓝 (Real.Gamma (1-s)*Real.sin (Real.pi*s/2))):=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (actualGammaOscillatory_limit hs hs1)
  rw [actualGammaOscConstant_real] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change (∫x in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) x).re=_
  simp_rw [intervalIntegral.integral_of_le hR.le]
  have hI:IntegrableOn (actualGammaLaplaceIntegrand (-s) (-Complex.I)) (Ioc 0 R):=by
    have H:=intervalIntegral.intervalIntegrable_rpow' (r:= -s) (a:=0) (b:=R) (by linarith : -1< -s)
    refine H.1.mono' (actualGammaLaplaceIntegrand_measurable _ _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx0:0<x:=hx.1
    rw [actualGammaLaplaceIntegrand_norm _ _ hx0]
    simp
  calc
    _ = ∫x in Ioc (0:ℝ) R,(actualGammaLaplaceIntegrand (-s) (-Complex.I) x).re := (integral_re hI).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      unfold actualGammaLaplaceIntegrand
      change (((x^(-s):ℝ):ℂ)*Complex.exp (-(-Complex.I)*(x:ℂ))).re=x^(-s)*Real.cos x
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_neg,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

end
end R532
