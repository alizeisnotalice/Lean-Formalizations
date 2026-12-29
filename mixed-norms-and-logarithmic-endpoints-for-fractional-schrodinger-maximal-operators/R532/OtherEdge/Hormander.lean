module
public import R532.OtherEdge.LPSquareL2
public import R532.CFJLZ36.GeometricSum
public import R532.ShortInteriorDilation
public import R532.ShortInteriorEnvelope

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def lpDecay (x:ℝ):ℝ:=((1+|x|)^2)⁻¹

theorem lpDecay_eq (x:ℝ):lpDecay x=shortInteriorEnvelope x:=by
  unfold lpDecay shortInteriorEnvelope
  rw [Real.rpow_neg (by positivity),Real.rpow_two]

theorem lpDecay_measurable:Measurable lpDecay:=by unfold lpDecay;fun_prop
theorem lpDecay_nonneg (x:ℝ):0≤lpDecay x:=by unfold lpDecay;positivity
theorem lpDecay_integrable:Integrable lpDecay:=by rw [show lpDecay=shortInteriorEnvelope from funext lpDecay_eq];exact shortInteriorEnvelope_integrable

theorem lpDecay_scale {N:ℝ}(hN:0<N):
    (∫⁻x,ENNReal.ofReal (lpDecay (N*x)))=ENNReal.ofReal (N⁻¹)*ENNReal.ofReal (∫x,lpDecay x):=by
  rw [shortInteriorLIntegral_scale hN lpDecay_measurable.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal lpDecay_integrable (ae_of_all _ lpDecay_nonneg)]

theorem lpKernel_far_pair {s C:ℝ}(hC:0<C)
    (hB:∀j:ℕ,∀x:ℝ,‖lpKernel s j x‖≤C*(2:ℝ)^j/(1+(2:ℝ)^j*|x|)^2)
    {w:ℝ}(hw:0<w){x u:ℝ}(hx:2*w≤|x|)(hu:|u|≤w)(j:ℕ):
    ‖lpKernel s j (x+u)-lpKernel s j x‖≤(20*C/((2:ℝ)^j*w^2))*lpDecay (x/w):=by
  let N:ℝ:=(2:ℝ)^j
  have hN:0<N:=by dsimp [N];positivity
  have hxa:|x|≤|x+u|+|u|:=by
    calc
      _=|x+u-u|:=by ring_nf
      _≤_:=abs_sub _ _
  have hx1:|x|/2≤|x+u|:=by linarith
  have hden:0<(1+N*|x+u|)^2:=by positivity
  have hden':0<(1+N*|x|)^2:=by positivity
  have hD:(1+N*|x|)^2≤4*(1+N*|x+u|)^2:=by
    have hh:1+N*|x|≤2*(1+N*|x+u|):=by nlinarith [mul_le_mul_of_nonneg_left hx1 hN.le]
    calc
      _≤(2*(1+N*|x+u|))^2:=pow_le_pow_left₀ (by positivity) hh 2
      _=_:=by ring
  have hab: C*N/(1+N*|x+u|)^2≤4*(C*N/(1+N*|x|)^2):=by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hden hden').2
    nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg hC.le hN.le)]
  have hg: C*N/(1+N*|x|)^2≤(4*C/(N*w^2))*lpDecay (x/w):=by
    have hx0:0< |x|:=by linarith
    rw [lpDecay,abs_div,abs_of_pos hw,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh:1+|x|/w≤2*|x|/w:=by
      have H:1≤ |x|/w:=(le_div_iff₀ hw).2 (by linarith)
      rw [mul_div_assoc];linarith
    calc
      _≤C*N*(2*|x|/w)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
      _=(4*C/(N*w^2))*(N*|x|)^2:=by field_simp;ring
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : N*|x|≤1+N*|x|) 2) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add ((hB j (x+u)).trans hab) (hB j x)).trans ?_)
  change 4*(C*N/(1+N*|x|)^2)+C*N/(1+N*|x|)^2≤(20*C/(N*w^2))*lpDecay (x/w)
  calc
    _=5*(C*N/(1+N*|x|)^2):=by ring
    _≤5*((4*C/(N*w^2))*lpDecay (x/w)):=mul_le_mul_of_nonneg_left hg (by norm_num)
    _=_:=by ring

end
end R532.OtherEdge
