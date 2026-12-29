module
public import R532.CFJLZ36.CumulativeAdjoint

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem inverse_bilinear {Z:ℝ→ℂ}(hZ:Measurable Z)(hI:Integrable Z)(f:GlideSchwartz):
    (∫x,(starRingEnd ℂ (𝓕⁻ Z x))*f x)=∫η,(starRingEnd ℂ (Z η))*(𝓕 f) η:=by
  let F:=fun z:ℝ×ℝ=>Complex.exp ((-2*Real.pi*z.1*z.2:ℝ)*Complex.I)*(starRingEnd ℂ (Z z.2))*f z.1
  have hP:Measurable (fun z:ℝ×ℝ=> -2*Real.pi*z.1*z.2):=(measurable_const.mul measurable_fst).mul measurable_snd
  have hF:Measurable F:=((Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hP).mul measurable_const)).mul
    (Complex.continuous_conj.measurable.comp (hZ.comp measurable_snd))).mul (f.continuous.measurable.comp measurable_fst)
  have hFI:Integrable F ((volume:Measure ℝ).prod volume):=by
    refine (f.integrable.norm.mul_prod hI.norm).mono' hF.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z=>by unfold F;rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_conj,mul_comm])
  have hL(x:ℝ):(starRingEnd ℂ (𝓕⁻ Z x))*f x=∫η,F (x,η):=by
    rw [Real.fourierInv_eq',←integral_conj,←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ (fun η=>by
      unfold F
      dsimp only
      rw [smul_eq_mul,map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
      congr 2
      rw [Real.inner_apply]
      push_cast;ring)
  have hR(η:ℝ):(∫x,F (x,η))=(starRingEnd ℂ (Z η))*(𝓕 f) η:=by
    rw [←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by
      unfold F
      dsimp only
      rw [smul_eq_mul]
      ring)
  calc
    _=∫x,∫η,F (x,η):=integral_congr_ae (ae_of_all _ hL)
    _=∫η,∫x,F (x,η):=integral_integral_swap hFI
    _=_:=integral_congr_ae (ae_of_all _ hR)

theorem cumulative_pair_tendsto {α s:ℝ}(hα:0<α)(hs:0 ≤ s){T:ℝ→ℝ}(hT:Measurable T)
    {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(f:GlideSchwartz):
    Tendsto (fun J:ℕ=>∫x,(starRingEnd ℂ (cumulativeAdjoint α s J T g x))*f x) atTop
      (𝓝 (∫y,(starRingEnd ℂ (g y))*actualEndpointMultiplier α s 0 0 0 (T y) y f)):=by
  let Z:=adjointFrequency α s T g
  have hZ:Continuous Z:=adjointFrequency_continuous hα s hT hg hI
  have hSpec(J:ℕ):Integrable (cumulativeSpectrum α s J T g):=
    (truncatedAdjointSpectrum_mem actualEndpointCutoff_smooth.continuous actualEndpointCutoff_zero hα s s
      (zero_lt_one.trans_le (freqN_ge_one J)) hT hg hI).1
  have hJ(J:ℕ):(∫x,(starRingEnd ℂ (cumulativeAdjoint α s J T g x))*f x)=
      ∫η,(starRingEnd ℂ ((actualEndpointCutoff (2*Real.pi*η/freqN J):ℂ)*Z η))*(𝓕 f) η:=by
    rw [cumulativeAdjoint_inverse α s J hT hg hI]
    have hM:Measurable (cumulativeSpectrum α s J T g):=(truncatedAdjointSpectrum_continuous actualEndpointCutoff_smooth.continuous hα s s _ hT hg hI).measurable
    rw [inverse_bilinear hM (hSpec J) f]
    simp_rw [cumulativeSpectrum_factor]
    rfl
  have hMain:=adjointFrequency_bilinear hα hs hT hg hI (𝓕 f)
  rw [fourierInv_fourier_eq] at hMain
  have hF:∀J:ℕ,AEStronglyMeasurable (fun η=>
        (starRingEnd ℂ ((actualEndpointCutoff (2*Real.pi*η/freqN J):ℂ)*Z η))*(𝓕 f) η) volume:=by
    intro J
    exact ((Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp (actualEndpointCutoff_smooth.continuous.comp
      ((continuous_const.mul continuous_id).div_const _))).mul hZ)).mul (𝓕 f).continuous).aestronglyMeasurable
  have hBound:∀J:ℕ,∀ᵐη∂volume,‖(starRingEnd ℂ ((actualEndpointCutoff (2*Real.pi*η/freqN J):ℂ)*Z η))*(𝓕 f) η‖≤
      (∫y,‖g y‖)*‖(𝓕 f) η‖:=by
    intro J;filter_upwards [] with η
    rw [norm_mul,Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg (actualEndpointCutoff_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by
      exact (mul_le_mul (actualEndpointCutoff_le_one _) (adjointFrequency_bound hs T g η) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)) (norm_nonneg _)
  have hInt:Integrable (fun η=>(∫y,‖g y‖)*‖(𝓕 f) η‖):=(𝓕 f).integrable.norm.const_mul _
  have hLim:∀ᵐη∂volume,Tendsto (fun J:ℕ=>(starRingEnd ℂ ((actualEndpointCutoff (2*Real.pi*η/freqN J):ℂ)*Z η))*(𝓕 f) η) atTop
      (𝓝 ((starRingEnd ℂ (Z η))*(𝓕 f) η)):=by
    filter_upwards [] with η
    obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt |2*Real.pi*η| (show (1:ℝ)<2 by norm_num)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with J hJ
    have hN:=zero_lt_one.trans_le (freqN_ge_one J)
    have hK:|2*Real.pi*η/freqN J| ≤1:=by
      rw [abs_div,abs_of_pos hN]
      apply (div_le_one hN).2
      exact hk.le.trans (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hJ)
    rw [actualEndpointCutoff_one _ hK,Complex.ofReal_one,one_mul]
  have Hd:=tendsto_integral_of_dominated_convergence _ hF hInt hBound hLim
  simpa only [←hJ, hMain, Z] using Hd

end
end R532.CFJLZ36
