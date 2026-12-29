module
public import R532.ActualCFJLZIndicatorSmooth

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def ForwardSupport (f:Packet)(S:Set Plane):Prop:=
  Function.support (fun ξ:Plane=>𝓕 f ξ) ⊆ S

theorem forwardSupport_mul {f g:Packet}{S T:Set Plane}
    (hf:ForwardSupport f S)(hg:ForwardSupport g T):
    ForwardSupport (packetMul f g) {ξ|∃s∈S,∃t∈T,s+t=ξ}:=by
  have hh:packetReflect (packetMul f g)=packetMul (packetReflect f) (packetReflect g):=by
    ext x
    simp only [packetReflect_apply,packetMul_apply]
  have hf':HasFreq (packetReflect f) S:=by
    unfold HasFreq
    simpa only [packetFreq_reflect,ForwardSupport] using hf
  have hg':HasFreq (packetReflect g) T:=by
    unfold HasFreq
    simpa only [packetFreq_reflect,ForwardSupport] using hg
  have h:=hasFreq_mul hf' hg'
  rw [←hh] at h
  unfold HasFreq at h
  simpa only [packetFreq_reflect,ForwardSupport] using h

theorem packet_forward_integral (f:Packet)(ξ:Plane):
    𝓕 f ξ=∫x,planePhase (-x) ξ*f x:=by
  rw [←SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  unfold planePhase
  rw [inner_neg_left]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem forward_translate (ψ:Packet)(y ξ:Plane):
    𝓕 (ψ.compSubConstCLM ℂ y) ξ=planePhase (-y) ξ*𝓕 ψ ξ:=by
  rw [packet_forward_integral,packet_forward_integral]
  have he:=plane_integral_add y (fun x=>planePhase (-x) ξ*ψ (x-y))
  simp only [SchwartzMap.compSubConstCLM_apply]
  rw [←he]
  simp only [add_sub_cancel_right,neg_add,planePhase_add]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem forwardSupport_translate {ψ:Packet}{S:Set Plane}(hψ:ForwardSupport ψ S)(y:Plane):
    ForwardSupport (ψ.compSubConstCLM ℂ y) S:=by
  intro ξ hξ
  apply hψ
  intro h
  apply hξ
  change 𝓕 (ψ.compSubConstCLM ℂ y) ξ=0
  rw [forward_translate]
  change 𝓕 ψ ξ=0 at h
  simp [h]

/-- Actual product with the full indicator convolution is a Schwartz
function; the multiplier is not assumed to be Schwartz. -/
def indicatorPacket (ψ:Packet)(E:Set Plane)(f:Packet):Packet:=
  SchwartzMap.smulLeftCLM ℂ (indicatorConvolution ψ E) f

@[simp] theorem indicatorPacket_apply (ψ:Packet)(E:Set Plane)(f:Packet)(x:Plane):
    indicatorPacket ψ E f x=indicatorConvolution ψ E x*f x:=by
  rw [indicatorPacket,SchwartzMap.smulLeftCLM_apply_apply (indicatorConvolution_temperate ψ E)]
  rfl

theorem plane_integral_sub_left {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (x:Plane)(f:Plane→F):
    (∫y,f (x-y))=∫y,f y:=
  ((volume:Measure Plane).measurePreserving_sub_left x).integral_comp (Homeomorph.subLeft x).measurableEmbedding f

/-- Genuine absolute product integrability, including indicator sets of
infinite area. Integrating the kernel's translate in y costs exactly
its L1 norm independently of x. -/
theorem indicatorProduct_integrable (ψ f:Packet)(E:Set Plane)(ξ:Plane):
    Integrable (fun p:Plane×Plane=>planePhase (-p.1) ξ*f p.1*ψ (p.1-p.2))
      ((volume:Measure Plane).prod (volume.restrict E)):=by
  let g:=fun p:Plane×Plane=>planePhase (-p.1) ξ*f p.1*ψ (p.1-p.2)
  have hc:Continuous g:=by
    unfold g planePhase
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with x
    change Integrable (fun y=>planePhase (-x) ξ*f x*ψ (x-y)) (volume.restrict E)
    exact (((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable ψ.integrable).integrableOn.const_mul _
  · have h(y:Plane):0 ≤ ‖ψ y‖:=norm_nonneg _
    have hψ:Integrable (fun y=>‖ψ y‖) volume:=ψ.integrable.norm
    have hf:Integrable (fun x=>‖f x‖) volume:=f.integrable.norm
    have hdom:Integrable (fun x=>‖f x‖*(∫y,‖ψ y‖)) volume:=hf.mul_const _
    apply hdom.mono' (hc.aestronglyMeasurable.norm.integral_prod_right')
    filter_upwards [] with x
    have htr:Integrable (fun y=>‖ψ (x-y)‖) volume:=
      ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable hψ
    have hin:0 ≤ ∫y in E,‖g (x,y)‖:=integral_nonneg fun y=>norm_nonneg _
    rw [Real.norm_of_nonneg hin]
    simp only [g,norm_mul,planePhase_norm,one_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral htr (ae_of_all _ fun y=>norm_nonneg _)).trans_eq
      (plane_integral_sub_left x (fun y=>‖ψ y‖))) (norm_nonneg _)

/-- Fourier support of the actual χ·f multiplier: Fubini over all of the
indicator set, not over a formal compact-frequency surrogate. -/
theorem indicatorPacket_forwardSupport {ψ f:Packet}{S T:Set Plane}
    (E:Set Plane)(hψ:ForwardSupport ψ S)(hf:ForwardSupport f T):
    ForwardSupport (indicatorPacket ψ E f) {ξ|∃s∈S,∃t∈T,s+t=ξ}:=by
  intro ξ hξ
  by_contra hbad
  apply hξ
  change 𝓕 (indicatorPacket ψ E f) ξ=0
  rw [packet_forward_integral]
  simp only [indicatorPacket_apply,indicatorConvolution]
  have hswap:=integral_integral_swap (f:=fun x y:Plane=>planePhase (-x) ξ*f x*ψ (x-y))
    (indicatorProduct_integrable ψ f E ξ)
  have h₁:(∫x,planePhase (-x) ξ*((∫y in E,ψ (x-y))*f x))=
      ∫x,∫y in E,planePhase (-x) ξ*f x*ψ (x-y):=by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [integral_const_mul]
    ring
  rw [h₁,hswap]
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  have h:=forwardSupport_mul (forwardSupport_translate hψ y) hf
  have hz:𝓕 (packetMul (ψ.compSubConstCLM ℂ y) f) ξ=0:=by
    by_contra hn
    exact hbad (h hn)
  rw [packet_forward_integral] at hz
  simp only [packetMul_apply,SchwartzMap.compSubConstCLM_apply] at hz
  convert hz using 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end
end R532.Decoupling
