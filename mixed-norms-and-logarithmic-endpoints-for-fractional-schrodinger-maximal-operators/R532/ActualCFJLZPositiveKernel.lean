module
public import R532.ActualCFJLZShearFourier
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def packetConj (f:Packet):Packet:=f.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem packetConj_apply (f:Packet)(x:Plane):packetConj f x=(starRingEnd ℂ) (f x):=rfl

theorem phase_conj (x y:Plane):(starRingEnd ℂ) (planePhase x y)=planePhase (-x) y:=by
  unfold planePhase
  rw [←Complex.exp_conj,inner_neg_left]
  simp [Complex.conj_ofReal,show (starRingEnd ℂ) 2=2 by exact map_ofNat _ 2]

theorem packetConj_fourier (f:Packet)(ξ:Plane):
    𝓕 (packetConj f) ξ=(starRingEnd ℂ) (𝓕 f (-ξ)):=by
  rw [packet_forward_integral,packet_forward_integral,←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [packetConj_apply,map_mul,phase_conj]
  unfold planePhase
  simp only [neg_neg,inner_neg_left,inner_neg_right]

theorem packetConj_support_box {f:Packet}{R:ℝ}(h:ForwardSupport f (freqBox R)):
    ForwardSupport (packetConj f) (freqBox R):=by
  intro ξ hξ
  have hh:𝓕 f (-ξ) ≠ 0:=by
    intro hz
    apply hξ
    change 𝓕 (packetConj f) ξ=0
    rw [packetConj_fourier,hz,map_zero]
  have hcap:=h hh
  unfold freqBox at hcap ⊢
  simpa only [mem_setOf_eq,PiLp.neg_apply,abs_neg] using hcap

def baseFrequencyBump : ContDiffBump (0:Plane):=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def frequencyBump : Packet:=
  (baseFrequencyBump.hasCompactSupport.toSchwartzMap (baseFrequencyBump.contDiff (n:=⊤))).postcompCLM Complex.ofRealCLM

@[simp] theorem frequencyBump_apply (x:Plane):frequencyBump x=(baseFrequencyBump x:ℂ):=rfl

theorem frequencyBump_box : Function.support (frequencyBump:Plane→ℂ) ⊆ freqBox (1/2):=by
  intro ξ hξ
  have h:baseFrequencyBump ξ ≠ 0:=by
    intro h; apply hξ; simpa [h]
  have hx:‖ξ‖ < 1/2:=by
    have hm:ξ∈Function.support (baseFrequencyBump:Plane→ℝ):=h
    rw [baseFrequencyBump.support_eq,Metric.mem_ball,dist_zero_right] at hm
    exact hm
  exact ⟨(PiLp.norm_apply_le ξ 0).trans hx.le,(PiLp.norm_apply_le ξ 1).trans hx.le⟩

def spatialBump : Packet:=𝓕⁻ frequencyBump

theorem spatialBump_forwardSupport : ForwardSupport spatialBump (freqBox (1/2)):=by
  simpa [ForwardSupport,spatialBump] using frequencyBump_box

theorem spatialBump_zero_ne : spatialBump 0 ≠ 0:=by
  unfold spatialBump
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,frequencyBump_apply]
  have h:0 < ∫x,baseFrequencyBump x:=integral_pos_of_integrable_nonneg_ne_zero baseFrequencyBump.continuous
    (baseFrequencyBump.continuous.integrable_of_hasCompactSupport baseFrequencyBump.hasCompactSupport) (fun x=>baseFrequencyBump.nonneg) (x:=0) (by rw [baseFrequencyBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [baseFrequencyBump]))]; norm_num)
  have he:=integral_ofReal (𝕜:=ℂ) (f:=fun x:Plane=>baseFrequencyBump x) (μ:=volume)
  have he':(∫x:Plane,(baseFrequencyBump x:ℂ))=(↑(∫x:Plane,(baseFrequencyBump x:ℝ)):ℂ):=by
    exact he
  rw [he']
  exact_mod_cast h.ne'

def positiveBump : Packet:=packetMul spatialBump (packetConj spatialBump)

theorem positiveBump_apply (x:Plane):positiveBump x=(‖spatialBump x‖^2:ℝ):=by
  simp [positiveBump,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem positiveBump_support : ForwardSupport positiveBump (freqBox 1):=by
  have h:=forwardSupport_mul spatialBump_forwardSupport (packetConj_support_box spatialBump_forwardSupport)
  intro ξ hξ
  rcases h hξ with ⟨a,ha,b,hb,rfl⟩
  rcases ha with ⟨h₀,h₁⟩
  rcases hb with ⟨h₂,h₃⟩
  show |(a+b) 0| ≤ 1 ∧ |(a+b) 1| ≤ 1
  simp only [PiLp.add_apply]
  exact ⟨(abs_add_le (a 0) (b 0)).trans (by linarith),(abs_add_le (a 1) (b 1)).trans (by linarith)⟩

theorem spatialBump_mass_pos : 0 < packetSquareEnergy spatialBump:=by
  unfold packetSquareEnergy
  exact integral_pos_of_integrable_nonneg_ne_zero (spatialBump.continuous.norm.pow _)
    (packet_pow_integrable _ (by norm_num)) (fun x=>sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr spatialBump_zero_ne))

def positiveKernel : Packet:=(↑(packetSquareEnergy spatialBump)⁻¹:ℂ) • positiveBump

theorem positiveKernel_apply (x:Plane):
    positiveKernel x=(↑(‖spatialBump x‖^2/packetSquareEnergy spatialBump):ℂ):=by
  simp [positiveKernel,positiveBump_apply]
  push_cast
  ring

theorem positiveKernel_re_nonneg (x:Plane):0 ≤ (positiveKernel x).re:=by
  rw [positiveKernel_apply,Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) spatialBump_mass_pos.le

theorem positiveKernel_real (x:Plane):positiveKernel x=((positiveKernel x).re:ℂ):=by
  rw [positiveKernel_apply,Complex.ofReal_re]

theorem positiveKernel_zero_ne:positiveKernel 0 ≠ 0:=by
  rw [positiveKernel_apply]
  exact_mod_cast (div_pos (sq_pos_of_pos (norm_pos_iff.mpr spatialBump_zero_ne)) spatialBump_mass_pos).ne'

theorem positiveKernel_integral:(∫x,positiveKernel x)=1:=by
  simp only [positiveKernel_apply,div_eq_mul_inv]
  have he:=integral_ofReal (𝕜:=ℂ) (f:=fun x:Plane=>‖spatialBump x‖^2*(packetSquareEnergy spatialBump)⁻¹) (μ:=volume)
  have he':(∫x:Plane,(↑(‖spatialBump x‖^2*(packetSquareEnergy spatialBump)⁻¹):ℂ))=
      (↑(∫x:Plane,‖spatialBump x‖^2*(packetSquareEnergy spatialBump)⁻¹):ℂ):=by exact he
  rw [he',integral_mul_const]
  change (↑(packetSquareEnergy spatialBump*(packetSquareEnergy spatialBump)⁻¹):ℂ)=1
  rw [mul_inv_cancel₀ spatialBump_mass_pos.ne',Complex.ofReal_one]

theorem positiveKernel_support : ForwardSupport positiveKernel (freqBox 1):=by
  intro ξ hξ
  apply positiveBump_support
  intro h
  apply hξ
  change 𝓕 positiveKernel ξ=0
  rw [positiveKernel,FourierTransform.fourier_smul,SchwartzMap.smul_apply]
  change 𝓕 positiveBump ξ=0 at h
  rw [h,smul_zero]

end
end R532.Decoupling
