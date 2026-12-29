module
public import R532.ActualEndpointFourier

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEndpointPhasePair_continuous {α:ℝ}(hα:0<α)(s γ κ τ t:ℝ):
    Continuous (fun p:ℝ×ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t p.1 p.2):=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  have hJ:Continuous (fun ξ=>actualJapanese ξ ^ (-s)):=
    (actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous
  have hA:Continuous (fun ξ=>((actualJapanese ξ^(-s)/actualLogWeight γ κ τ ξ:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp (hJ.div (actualLogWeight_smooth γ κ τ).continuous
      (fun x=>(actualLogWeight_pos γ κ τ x).ne'))
  have hP:Continuous (fun p:ℝ×ℝ=>1*p.1*p.2+t*|p.2|^α):=
    ((continuous_const.mul continuous_fst).mul continuous_snd).add
      (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_abs.comp continuous_snd)))
  exact (hA.comp continuous_snd).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hP).mul continuous_const))

theorem actualEndpoint_phase_shift (α s γ κ τ t x y ξ:ℝ):
    actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ *
      Complex.exp (((-y*ξ:ℝ):ℂ)*Complex.I)=
    actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t (x-y) ξ:=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem actualEndpoint_truncated_measurable {α M:ℝ}(hα:0<α)(hM:0<M)(s γ κ τ t:ℝ):
    StronglyMeasurable (actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t):=by
  let ν:=volume.restrict (Ioc (-(M*4)) (M*4))
  let F:ℝ×ℝ→ℂ:=fun p=>(actualEndpointCutoff (p.2/M):ℂ)*
    actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t p.1 p.2
  have hF:Continuous F:=
    (Complex.continuous_ofReal.comp (actualEndpointCutoff_smooth.continuous.comp (continuous_snd.div_const M))).mul
      (actualEndpointPhasePair_continuous hα s γ κ τ t)
  have H:StronglyMeasurable (fun x=>∫ξ, F (x,ξ) ∂ν):=hF.stronglyMeasurable.integral_prod_right'
  convert H.div stronglyMeasurable_const using 1
  funext x
  unfold actualSmoothTruncatedKernel
  rw [intervalIntegral.integral_of_le (show -(M*4)≤M*4 by linarith)]
  rfl

/-- Genuine Fourier inversion of a compactly supported multiplier by Fubini. -/
theorem actualEndpoint_truncated_convolution {α M:ℝ}(hα:0<α)(hM:0<M)
    (s γ κ τ t x:ℝ)(f:SchwartzMap ℝ ℂ):
    actualEndpointTruncatedMultiplier M α s γ κ τ t x f =
      ∫y,actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t (x-y)*f y:=by
  let ν:=volume.restrict (Ioc (-(M*4)) (M*4))
  let A:ℝ→ℂ:=fun ξ=>(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ
  let P:ℝ→ℝ→ℂ:=fun ξ y=>Complex.exp (((-y*ξ:ℝ):ℂ)*Complex.I)
  let F:ℝ→ℝ→ℂ:=fun ξ y=>A ξ*P ξ y*f y
  have hA:Continuous A:=
    (Complex.continuous_ofReal.comp (actualEndpointCutoff_smooth.continuous.comp (continuous_id.div_const M))).mul
      (actualFractionalPhysicalRay_continuous hα 1 s γ κ τ t x)
  have hP:Continuous (Function.uncurry P):=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_snd.neg.mul continuous_fst)).mul continuous_const)
  have hF:Continuous (Function.uncurry F):=((hA.comp continuous_fst).mul hP).mul (f.continuous.comp continuous_snd)
  have hPN(ξ y:ℝ):‖P ξ y‖=1:=Complex.norm_exp_ofReal_mul_I _
  have hFN(ξ y:ℝ):‖F ξ y‖=‖A ξ‖*‖f y‖:=by
    unfold F;rw [norm_mul,norm_mul,hPN,mul_one]
  have hAi:Integrable A ν:=hA.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hI:Integrable (Function.uncurry F) (ν.prod volume):=by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    constructor
    · apply ae_of_all
      intro ξ
      apply (f.integrable.norm.const_mul ‖A ξ‖).mono'
        ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      exact ae_of_all _ (fun y=>(hFN ξ y).le)
    · have he:(fun ξ=>∫y,‖F ξ y‖)=(fun ξ=>‖A ξ‖*(∫y,‖f y‖)):=by
        funext ξ
        simp_rw [hFN,integral_const_mul]
      change Integrable (fun ξ=>∫y,‖F ξ y‖) ν
      rw [he]
      exact hAi.norm.mul_const _
  have hFirst(ξ:ℝ):(∫y,F ξ y)=A ξ*actualEndpointFourier f ξ:=by
    unfold F
    simp_rw [mul_assoc]
    rw [integral_const_mul,actualEndpointFourier_integral]
  have hSecond( y:ℝ):(∫ξ,F ξ y ∂ν)=
      (∫ξ,(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t (x-y) ξ ∂ν)*f y:=by
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ (fun ξ=>by unfold F A P; dsimp only; rw [mul_assoc (actualEndpointCutoff (ξ/M):ℂ),actualEndpoint_phase_shift])
  unfold actualEndpointTruncatedMultiplier
  rw [intervalIntegral.integral_of_le (show -(M*4)≤M*4 by linarith)]
  change (∫ξ,A ξ*actualEndpointFourier f ξ ∂ν)/(2*(Real.pi:ℂ))=_
  simp_rw [←hFirst]
  rw [integral_integral_swap hI,←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    dsimp only
    rw [hSecond]
    unfold actualSmoothTruncatedKernel
    rw [intervalIntegral.integral_of_le (show -(M*4)≤M*4 by linarith)]
    change ((∫ξ,(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t (x-y) ξ ∂ν)*f y)/(2*(Real.pi:ℂ))=_
    ring)

theorem actualEndpoint_reflected_integrable {E:ℝ→ℝ}(hE:Integrable E)(x:ℝ):
    Integrable (fun y=>E (x-y)):=by
  have H:Integrable (fun y=>E (x+y)):=
    (measurePreserving_add_left (volume:Measure ℝ) x).integrable_comp_of_integrable hE
  have H':Integrable ((fun y=>E (x+y)) ∘ (fun y:ℝ=> -y)):=
    (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable H
  change Integrable (fun y=>E (x+(-y))) at H'
  simpa only [sub_eq_add_neg] using H'

/-- The actual multiplier equals the genuine improper oscillatory kernel
convolution, including the logarithmic endpoint for which the common
integrable envelope has been proved. -/
theorem actualEndpoint_convolution {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t|≤1)(γ κ τ x:ℝ)(f:SchwartzMap ℝ ℂ)
    {E:ℝ→ℝ}(hE:Integrable E)(hPos:∀x,0≤E x)
    (hB:∀r:ℝ,r≠0→∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤E r):
    actualEndpointMultiplier α s γ κ τ t x f =
      ∫y,actualFractionalKernel α s γ κ τ t (x-y)*f y:=by
  let C:=SchwartzMap.seminorm ℝ 0 0 f
  let K:=fun M:ℝ=>actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t
  have hLim:Tendsto (fun M:ℝ=>∫y,K M (x-y)*f y) atTop
      (𝓝 (∫y,actualFractionalKernel α s γ κ τ t (x-y)*f y)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>C*E (x-y))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
      exact (((actualEndpoint_truncated_measurable hα hM s γ κ τ t).comp_measurable
        (continuous_const.sub continuous_id).measurable).mul f.continuous.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
      filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
      rw [norm_mul]
      calc
        _≤E (x-y)*C:=mul_le_mul (hB _ (sub_ne_zero.mpr hy.symm) M hM)
          (SchwartzMap.norm_le_seminorm ℝ f y) (norm_nonneg _) (hPos _)
        _=C*E (x-y):=mul_comm _ _
    · exact (actualEndpoint_reflected_integrable hE x).const_mul C
    · filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
      exact (actual_kernel_smooth_limit hα hα1 hs ht (sub_ne_zero.mpr hy.symm) γ κ τ
        actualEndpointCutoff (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even
        (a:=1) (S:=4) (by norm_num) (by norm_num)
        (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))).mul_const _
  apply tendsto_nhds_unique (actualEndpointTruncatedMultiplier_limit hα hs γ κ τ t x f)
  apply hLim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  exact (actualEndpoint_truncated_convolution hα hM s γ κ τ t x f).symm

end
end R532
