module
public import R532.ActualCFJLZKernelWeight

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem weightEnvelope_growth {C:ℝ}(hC:0 ≤ C)(N:ℕ)(z:Plane):
    (weightEnvelope C N z)^2 ≤ (1+2*C)^(2*N)*(1+‖z‖^(2*N)):=by
  have h0:|z 0| ≤ ‖z‖:=PiLp.norm_apply_le z 0
  have h1:|z 1| ≤ ‖z‖:=PiLp.norm_apply_le z 1
  have h:1+C*(|z 0|+|z 1|) ≤ 1+2*C*‖z‖:=by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h0 h1) hC]
  unfold weightEnvelope
  rw [←pow_mul, Nat.mul_comm N 2]
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  by_cases hz:‖z‖ ≤ 1
  · calc
      _ ≤ (1+2*C)^(2*N):=pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*C by positivity)]) _
      _ ≤ _:=by nlinarith [mul_nonneg (show 0 ≤ (1+2*C)^(2*N) by positivity) (show 0 ≤ ‖z‖^(2*N) by positivity)]
  · have hh:1+2*C*‖z‖ ≤ (1+2*C)*‖z‖:=by linarith [le_of_lt (lt_of_not_ge hz)]
    calc
      _ ≤ ((1+2*C)*‖z‖)^(2*N):=pow_le_pow_left₀ (by positivity) hh _
      _ ≤ _:=by rw [mul_pow]; nlinarith [show 0 ≤ (1+2*C)^(2*N) by positivity]

def packetSix (ψ:Packet):Packet :=
  let q:=packetTriple ψ ψ
  packetMul q q

@[simp] theorem packetSix_norm (ψ:Packet)(z:Plane):‖packetSix ψ z‖=‖ψ z‖^6:=by
  simp [packetSix,packetTriple,norm_mul]
  ring

theorem kernelUpperMoment_integrable (ψ:Packet){C:ℝ}(hC:0 ≤ C)(N:ℕ):
    Integrable (fun z=>‖ψ z‖^6*(weightEnvelope C N z)^2) volume:=by
  have h₁:Integrable (fun z=>‖ψ z‖^6) volume:= packet_pow_integrable ψ (by norm_num)
  have h₂:Integrable (fun z:Plane=>‖z‖^(2*N)*‖ψ z‖^6) volume:=by
    simpa only [packetSix_norm] using (packetSix ψ).integrable_pow_mul volume (2*N)
  have h₃:Integrable (fun z:Plane=>(1+2*C)^(2*N)*(‖ψ z‖^6+‖z‖^(2*N)*‖ψ z‖^6)) volume:=
    (h₁.add h₂).const_mul _
  have hm:Continuous (fun z:Plane=>‖ψ z‖^6*(weightEnvelope C N z)^2):=
    (ψ.continuous.norm.pow _).mul ((weightEnvelope_continuous C N).pow _)
  refine h₃.mono' hm.aestronglyMeasurable (ae_of_all _ fun z=>?_ )
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖ψ z‖^6*((1+2*C)^(2*N)*(1+‖z‖^(2*N))):=mul_le_mul_of_nonneg_left (weightEnvelope_growth hC N z) (by positivity)
    _ = _:=by ring

theorem kernelLowerMoment_integrable (ψ:Packet){C:ℝ}(hC:0 ≤ C)(N:ℕ):
    Integrable (fun z=>‖ψ z‖^6*(1/(weightEnvelope C N z)^2)) volume:=by
  have hi:=packet_pow_integrable ψ (p:=6) (by norm_num)
  have hp(z:Plane):0 < weightEnvelope C N z:=lt_of_lt_of_le zero_lt_one (weightEnvelope_one_le hC N z)
  have hm:Continuous (fun z:Plane=>‖ψ z‖^6*(1/(weightEnvelope C N z)^2)):=
    (ψ.continuous.norm.pow _).mul (continuous_const.div ((weightEnvelope_continuous C N).pow _) (fun z=>pow_ne_zero _ (hp z).ne'))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (by positivity)]
  have h:1 ≤ (weightEnvelope C N z)^2:=one_le_pow₀ (weightEnvelope_one_le hC N z)
  have hle:1/(weightEnvelope C N z)^2 ≤ 1:=by rw [div_le_iff₀ (sq_pos_of_pos (hp z))]; simpa using h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg (ψ z)) 6)

theorem kernelUpperMoment_lt_top (ψ:Packet){C:ℝ}(hC:0 ≤ C)(N:ℕ):
    kernelUpperMoment ψ C N < ∞:=by
  unfold kernelUpperMoment
  simp only [sixthDensity,←ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  rw [←ofReal_integral_eq_lintegral_ofReal (kernelUpperMoment_integrable ψ hC N)
    (ae_of_all _ fun z=>by positivity)]
  exact ENNReal.ofReal_lt_top

theorem kernelLowerMoment_pos (ψ:Packet){C:ℝ}(hC:0 ≤ C)(N:ℕ)(hψ:ψ 0 ≠ 0):
    0 < kernelLowerMoment ψ C N:=by
  unfold kernelLowerMoment
  simp only [sixthDensity,←ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  have hp(z:Plane):0 < weightEnvelope C N z:=lt_of_lt_of_le zero_lt_one (weightEnvelope_one_le hC N z)
  have hm:Continuous (fun z:Plane=>‖ψ z‖^6*(1/(weightEnvelope C N z)^2)):=
    (ψ.continuous.norm.pow _).mul (continuous_const.div ((weightEnvelope_continuous C N).pow _) (fun z=>pow_ne_zero _ (hp z).ne'))
  have hpos:(0:ℝ)<‖ψ 0‖^6*(1/(weightEnvelope C N 0)^2):=
    mul_pos (pow_pos (norm_pos_iff.2 hψ) _) (one_div_pos.2 (sq_pos_of_pos (hp _)))
  rw [←ofReal_integral_eq_lintegral_ofReal (kernelLowerMoment_integrable ψ hC N)
    (ae_of_all _ fun z=>by positivity),ENNReal.ofReal_pos]
  exact integral_pos_of_integrable_nonneg_ne_zero hm (kernelLowerMoment_integrable ψ hC N)
    (fun z=>by positivity) hpos.ne'

theorem kernelLowerMoment_lt_top (ψ:Packet){C:ℝ}(hC:0 ≤ C)(N:ℕ):
    kernelLowerMoment ψ C N < ∞:=by
  unfold kernelLowerMoment
  simp only [sixthDensity,←ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  rw [←ofReal_integral_eq_lintegral_ofReal (kernelLowerMoment_integrable ψ hC N)
    (ae_of_all _ fun z=>by positivity)]
  exact ENNReal.ofReal_lt_top

end
end R532.Decoupling
