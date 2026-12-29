module
public import R532.Gliding.ShortTimeFiniteEnvelope
public import R532.Gliding.ShortTimeOperator
public import R532.ActualEndpointConvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem shortPaperInverse_symbol (s γ η:ℝ):glidePaperSymbol (-s) (-γ) 0 0 η=
    ((actualJapanese (2*Real.pi*η)^(-s)/actualLogWeight γ 0 0 (2*Real.pi*η):ℝ):ℂ):=by
  unfold glidePaperSymbol actualLogWeight
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,Real.rpow_neg (actualLogLevel_pos 1 _).le,div_eq_mul_inv,mul_one,mul_one]

theorem shortWeightedFourier (s γ:ℝ)(f:GlideSchwartz)(η:ℝ):
    (𝓕 f) η=glidePaperSymbol (-s) (-γ) 0 0 η*(𝓕 (shortWeightedInput s γ f)) η:=by
  have H:𝓕 f=𝓕 (shortWeightedInput (-s) (-γ) (shortWeightedInput s γ f)):=by rw [shortWeightedInverse]
  rw [H]
  conv_lhs=>unfold shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]
  rfl

theorem shortObserve_endpointMultiplier (α s γ t:ℝ)(f:GlideSchwartz)(x:ℝ):
    glideObserve α t f x=actualEndpointMultiplier α s γ 0 0 t x (shortWeightedInput s γ f):=by
  let g:=shortWeightedInput s γ f
  let H:=fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t x ξ*actualEndpointFourier g ξ
  have hπ:0<2*Real.pi:=by positivity
  unfold glideObserve
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply]
  change (∫η:ℝ,Complex.exp ((2*Real.pi*(η*x):ℝ)*Complex.I) • glideWaveFourier α t f η)=_
  have HH:(∫η:ℝ,H (2*Real.pi*η))=(∫ξ:ℝ,H ξ)/(2*(Real.pi:ℂ)):=by
    rw [Measure.integral_comp_mul_left H (2*Real.pi),abs_of_pos (inv_pos.mpr hπ),Complex.real_smul,Complex.ofReal_inv]
    push_cast;ring
  change _=(∫ξ:ℝ,H ξ)/(2*(Real.pi:ℂ))
  rw [←HH]
  apply integral_congr_ae
  apply ae_of_all
  intro η
  unfold glideWaveFourier H actualFractionalPhysicalRayIntegrand actualEndpointFourier glidePhase actualPhaseExp
  simp only [one_mul,smul_eq_mul]
  rw [show (2*Real.pi*η)/(2*Real.pi)=η by field_simp]
  have HF:=shortWeightedFourier s γ f η
  rw [shortPaperInverse_symbol] at HF
  change _*(Complex.exp _*(𝓕 f) η)=_
  rw [HF,show ((x*(2*Real.pi*η)+t*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I=
     ((2*Real.pi*(η*x):ℝ):ℂ)*Complex.I+((t*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_add]
  ring

theorem shortObserve_zero (α:ℝ)(f:GlideSchwartz)(x:ℝ):glideObserve α 0 f x=f x:=by
  have H:glideWaveFourier α 0 f=𝓕 f:=by funext η;simp [glideWaveFourier,glidePhase]
  unfold glideObserve
  rw [H]
  have Hh:(𝓕⁻ (𝓕 f:GlideSchwartz):GlideSchwartz)=f:=fourierInv_fourier_eq f
  have HH:=congrArg (fun g:GlideSchwartz=>g x) Hh
  simpa only [SchwartzMap.fourierInv_coe] using HH

theorem shortTime_finite_common {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∃E:ℝ→ℝ,Integrable E∧(∀x,0≤E x)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α s γ 0 0 t x‖≤E x ∧
        ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t x‖≤E x:=by
  by_cases H:α/2<s
  · exact actualEndpoint_common_envelope_power hα hα1 H hs1 γ 0 0
  · have hs0:s≤α/2:=le_of_not_gt H
    have hsH:s<1/2:=by linarith
    have hK:actualKernelKappa α s=1-s+α*(1/2-s)/(1-α):=by
      rw [shortTimeKernelKappa hα hα1]
      unfold shortTimeTheta
      rw [max_eq_left (by linarith:0≤1/2-s)]
      ring
    have hK1:actualKernelKappa α s≤1:=hκ.trans_le ((div_le_one (zero_lt_one.trans_le hb)).mpr hb)
    have hS:α/2≤s:=by
      rw [hK] at hK1
      have H':α*(1/2-s)/(1-α)≤s:=by linarith
      have H'':= (div_le_iff₀ (sub_pos.mpr hα1)).mp H'
      nlinarith only [H'']
    have hsEq:s=α/2:=le_antisymm hs0 hS
    have hOne:1-s+α*(1/2-s)/(1-α)=1:=by
      rw [hsEq]
      field_simp [sub_ne_zero.mpr hα1.ne'] <;> ring
    have hbEq:b=1:=by
      rw [hK,hOne] at hκ
      have H':=(eq_div_iff (ne_of_gt (zero_lt_one.trans_le hb))).mp hκ
      simpa using H'
    rw [hbEq,one_mul] at hγ
    rw [hsEq]
    exact actualEndpoint_common_envelope_log hα hα1 hγ

theorem shortKernel_integrable_mul {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t| ≤1)
    (γ x:ℝ)(g:GlideSchwartz){E:ℝ→ℝ}(hE:Integrable E)(hPos:∀x,0≤E x)
    (hB:∀r:ℝ,r≠0→‖actualFractionalKernel α s γ 0 0 t r‖≤E r):
    Integrable (fun y=>actualFractionalKernel α s γ 0 0 t (x-y)*g y):=by
  have hM:AEStronglyMeasurable (fun y=>actualFractionalKernel α s γ 0 0 t (x-y)) volume:=by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f:=fun n:ℕ=>fun y=>actualSmoothTruncatedKernel actualEndpointCutoff 4 ((n:ℝ)+1) α s γ 0 0 t (x-y))
    · intro n
      exact (((actualEndpoint_truncated_measurable hα (by positivity : 0<(n:ℝ)+1) s γ 0 0 t).comp_measurable (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
    · filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
      have H:=actual_kernel_smooth_limit hα hα1 hs ht (sub_ne_zero.mpr hy.symm) γ 0 0 actualEndpointCutoff
        (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even (a:=1) (S:=4) (by norm_num) (by norm_num)
        (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))
      exact H.comp (tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith))
  let C:=SchwartzMap.seminorm ℝ 0 0 g
  refine ((actualEndpoint_reflected_integrable hE x).const_mul C).mono' (hM.mul g.continuous.aestronglyMeasurable) ?_
  filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
  rw [norm_mul]
  exact (mul_le_mul (hB _ (sub_ne_zero.mpr hy.symm)) (SchwartzMap.norm_le_seminorm ℝ g y) (norm_nonneg _) (hPos _)).trans_eq (by ring)

theorem shortDifferenceObserve_convolution {α s b γ t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(ht:|t| ≤1)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceObserve α t f x=
      ∫y,(actualFractionalKernel α s γ 0 0 t (x-y)-actualFractionalKernel α s γ 0 0 0 (x-y))*shortWeightedInput s γ f y:=by
  obtain ⟨E,hE,hPos,hB⟩:=shortTime_finite_common hα hα1 hs hs1 hb hγ hκ
  let g:=shortWeightedInput s γ f
  have ht0:|(0:ℝ)| ≤1:=by norm_num
  unfold shortDifferenceObserve
  rw [←shortObserve_zero α f x,shortObserve_endpointMultiplier α s γ t f x,shortObserve_endpointMultiplier α s γ 0 f x]
  rw [actualEndpoint_convolution hα hα1 hs ht γ 0 0 x g hE hPos (fun r hr=> (hB t ht r hr).2),
    actualEndpoint_convolution hα hα1 hs ht0 γ 0 0 x g hE hPos (fun r hr=>(hB 0 ht0 r hr).2)]
  rw [←integral_sub (shortKernel_integrable_mul hα hα1 hs ht γ x g hE hPos (fun r hr=>(hB t ht r hr).1))
    (shortKernel_integrable_mul hα hα1 hs ht0 γ x g hE hPos (fun r hr=>(hB 0 ht0 r hr).1))]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>(sub_mul _ _ _).symm)

end
end R532
