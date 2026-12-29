module
public import R532.ActualCFJLZTelescopingTerms

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def bandBump (R:ℝ)(hR:0<R):ContDiffBump (0:Plane):=⟨2*R,3*R,by positivity,by linarith⟩

def bandCutoff (R:ℝ)(hR:0<R):Packet:=
    ((bandBump R hR).hasCompactSupport.toSchwartzMap ((bandBump R hR).contDiff (n:=⊤))).postcompCLM Complex.ofRealCLM

def bandKernel (R:ℝ)(hR:0<R):Packet:=𝓕⁻ (bandCutoff R hR)

theorem bandCutoff_one (R:ℝ)(hR:0<R){x:Plane}(hx:x∈freqBox R):bandCutoff R hR x=1:=by
  change ((bandBump R hR x:ℝ):ℂ)=1
  have hn:‖x‖≤2*R:=by
    obtain ⟨h₀,h₁⟩:=hx
    have he:=EuclideanSpace.norm_sq_eq x
    simp only [Fin.sum_univ_two,Real.norm_eq_abs] at he
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₀ 2,pow_le_pow_left₀ (abs_nonneg _) h₁ 2,norm_nonneg x]
  rw [(bandBump R hR).one_of_mem_closedBall]
  · norm_num
  · simpa [Metric.mem_closedBall,dist_zero_right,bandBump] using hn

theorem bandKernel_reproduces (R:ℝ)(hR:0<R)(f:Packet)(hf:ForwardSupport f (freqBox R)):
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (bandKernel R hR)=f:=by
  apply (FourierTransform.fourierCLE ℂ Packet).injective
  rw [show (FourierTransform.fourierCLE ℂ Packet) (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (bandKernel R hR))=
    𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (bandKernel R hR)) by rfl]
  rw [SchwartzMap.fourier_convolution,bandKernel,FourierTransform.fourier_fourierInv_eq]
  ext x
  simp only [SchwartzMap.pairing_apply_apply,ContinuousLinearMap.mul_apply']
  by_cases hx:𝓕 f x=0
  · simp [hx]
  · rw [bandCutoff_one R hR (hf hx),mul_one]; rfl

theorem band_reproduction_integral (R:ℝ)(hR:0<R)(f:Packet)(hf:ForwardSupport f (freqBox R))(x:Plane):
    f x=∫y,f y*bandKernel R hR (x-y):=by
  conv_lhs => rw [←bandKernel_reproduces R hR f hf,SchwartzMap.convolution_apply,MeasureTheory.convolution_def]
  rfl

def packetAbsMass (f:Packet):ℝ≥0∞:=∫⁻y,ENNReal.ofReal ‖f y‖

theorem packetAbsMass_lt_top (f:Packet):packetAbsMass f<⊤:=by
  unfold packetAbsMass
  rw [←ofReal_integral_eq_lintegral_ofReal f.integrable.norm (ae_of_all _ fun x=>norm_nonneg _)]
  exact ENNReal.ofReal_lt_top

def kernelAt (ψ:Packet)(x y:Plane):ℝ≥0∞:=ENNReal.ofReal ‖ψ (x-y)‖

theorem kernelAt_mass (ψ:Packet)(x:Plane):(∫⁻y,kernelAt ψ x y)=packetAbsMass ψ:=by
  unfold kernelAt packetAbsMass
  exact (volume:Measure Plane).measurePreserving_sub_left x |>.lintegral_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding (fun y=>ENNReal.ofReal ‖ψ y‖)

theorem band_pointwise_sixth (R:ℝ)(hR:0<R)(f:Packet)(hf:ForwardSupport f (freqBox R))(x:Plane):
    sixthDensity f x≤(packetAbsMass (bandKernel R hR))^5*
      (∫⁻y,kernelAt (bandKernel R hR) x y*sixthDensity f y):=by
  let ψ:=bandKernel R hR
  let μ:Measure Plane:=volume.withDensity (kernelAt ψ x)
  let g:Plane→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖f y‖
  have hk:Measurable (kernelAt ψ x):=by unfold kernelAt; fun_prop
  have hg:Measurable g:=f.continuous.norm.measurable.ennreal_ofReal
  have hnorm:ENNReal.ofReal ‖f x‖≤∫⁻y,g y ∂μ:=by
    rw [band_reproduction_integral R hR f hf x,lintegral_withDensity_eq_lintegral_mul _ hk hg]
    apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
    rw [ofReal_integral_eq_lintegral_ofReal]
    · apply lintegral_mono; intro y
      simp only [norm_mul,kernelAt,g,Pi.mul_apply,ENNReal.ofReal_mul (norm_nonneg _)]
      rw [mul_comm]
    · have hI:Integrable (fun y:Plane=>ψ (x-y)) volume:=
        ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable ψ.integrable
      apply (hI.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
        ((f.continuous.mul (ψ.continuous.comp (continuous_const.sub continuous_id))).norm.measurable.aestronglyMeasurable)
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change ‖f y*ψ (x-y)‖≤_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f y) (norm_nonneg _)
    · exact ae_of_all _ fun y=>norm_nonneg _
  have hholder:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p:=6) (q:=6/5)
    (by norm_num [Real.holderConjugate_iff]) hg.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  have h₁:(∫⁻y,(g y)^ (6:ℝ) ∂μ)=∫⁻y,kernelAt ψ x y*sixthDensity f y:=by
    rw [lintegral_withDensity_eq_lintegral_mul _ hk (hg.pow_const _)]
    apply lintegral_congr
    intro y
    change kernelAt ψ x y*g y^(6:ℝ)=_
    rw [show (6:ℝ)=(6:ℕ) from by norm_num,ENNReal.rpow_natCast]
    simp [g,sixthDensity,ENNReal.ofReal_pow (norm_nonneg _)]
  have h₂:(∫⁻y,(1:ℝ≥0∞)^(6/5:ℝ) ∂μ)=packetAbsMass ψ:=by
    simp only [ENNReal.one_rpow,lintegral_const,one_mul,μ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact kernelAt_mass ψ x
  have hhh:ENNReal.ofReal ‖f x‖≤(∫⁻y,kernelAt ψ x y*sixthDensity f y)^(1/6:ℝ)*
      (packetAbsMass ψ)^(1/(6/5):ℝ):=by
    apply hnorm.trans
    simpa only [Pi.mul_apply,mul_one,h₁,h₂] using hholder
  have hh:=pow_le_pow_left' hhh 6
  rw [mul_pow,←ENNReal.rpow_mul_natCast,←ENNReal.rpow_mul_natCast] at hh
  norm_num at hh
  rw [←ofReal_norm] at hh
  rw [←ENNReal.ofReal_pow (norm_nonneg _)] at hh
  simpa [sixthDensity,mul_comm] using hh

end
end R532.Decoupling
