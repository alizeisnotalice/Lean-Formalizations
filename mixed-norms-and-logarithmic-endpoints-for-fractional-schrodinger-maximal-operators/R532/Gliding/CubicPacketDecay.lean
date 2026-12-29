module
public import R532.Gliding.CubicPhysicalScales

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff ComplexConjugate
noncomputable section

def cubicPacketDistance (α a N X σ t x:ℝ):ℝ:=
  |x+cubicPacketV α N*t-(X+cubicPacketV α N*σ)|/cubicPacketR α a N

theorem cubicPacketDistance_nonneg {α a N:ℝ}(ha:0<a)(hN:0<N)(X σ t x:ℝ):
    0≤cubicPacketDistance α a N X σ t x:=by unfold cubicPacketDistance cubicPacketR;positivity

theorem cubicWeighted_decay {α a γ κ δ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hδ:0<δ)(hδ₁:δ≤1/4):
    ∃C>0,∀(N:ℝ)(hN:0<N)(hlam:1≤cubicPacketLambda α a N),∀X σ:ℝ,a≤σ→σ≤2*a→∀x:ℝ,
      let lam:=cubicPacketLambda α a N
      let h:=cubicPacketH α a N
      let f:=cubicWeightedPacket α (α/6) γ κ N lam h δ X σ hN hlam (by unfold h cubicPacketH cubicPacketLambda;positivity) hδ
      ‖f x‖≤C*actualLogWeight 0 γ κ N/(1+cubicPacketDistance α a N X σ 0 x)^2 ∧
      ‖deriv f x‖≤C*actualLogWeight 0 γ κ N*N/(1+cubicPacketDistance α a N X σ 0 x)^2:=by
  obtain ⟨M,hM,hBump⟩:=cubicBumpComplex_bounds δ
  obtain ⟨M',hM',hDeriv⟩:=cubicWeightedDerivAmp_bounds hδ hδ₁
  let C₀:=cubicOscTailConstant α M
  let C₁:=cubicOscTailConstant α M'
  let C:=2*max C₀ C₁*a^(-1/6:ℝ)+1
  have hC₀:0≤C₀:=by unfold C₀ cubicOscTailConstant;exact (by positivity : 0≤336*M).trans (le_max_right _ _)
  have hC₁:0≤C₁:=by unfold C₁ cubicOscTailConstant;exact (by positivity : 0≤336*M').trans (le_max_right _ _)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro N hN hlam X σ hσ hσ' x
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let b:=cubicLinear α N h X σ 0 x
  let c:=cubicQuadratic α N lam σ 0
  let d:=cubicPacketDistance α a N X σ 0 x
  let w:=actualLogWeight 0 γ κ N
  let s:=α/6
  obtain ⟨hlam₀,hh,hr,hv,hhN,_,_,_,_,_⟩:=cubicPacketScales hα ha hN
  have hW:0<w:=actualLogWeight_pos _ _ _ _
  have hd:0≤d:=cubicPacketDistance_nonneg ha hN X σ 0 x
  have hc:=cubicPacket_c_negative hα ha hN hσ hσ' (show -2*a≤(0:ℝ) by linarith) le_rfl
  have hRatio:|b|/lam=d:=cubicPacket_b_ratio hα ha hN
  obtain ⟨ha₀,ha₁,hda₀,hda₁⟩:=cubicBumpComplex_boundary hδ
  obtain ⟨hda'₀,hda'₁,hdda₀,hdda₁⟩:=cubicWeightedDerivAmp_boundary hδ lam
  have H₀:=cubicOsc_tail (b:=b) hα hα₁ hlam hδ (hδ₁.trans (by norm_num)) hM hc.1 hc.2 _ ((cubicBumpComplex_smooth δ).of_le (by norm_num)) hBump ha₀ ha₁ hda₀ hda₁
  have H₁:=cubicOsc_tail (b:=b) hα hα₁ hlam hδ (hδ₁.trans (by norm_num)) hM' hc.1 hc.2 _ ((cubicWeightedDerivAmp_smooth lam δ).of_le (by norm_num)) (hDeriv lam hlam) hda'₀ hda'₁ hdda₀ hdda₁
  rw [hRatio] at H₀ H₁
  let f:=cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ
  let P:=cubicWeightedPositiveObserve α s γ κ N lam h δ X σ 0 x
  let Q:=cubicWeightedPositiveDerivative α s γ κ N lam h δ X σ x
  have hScale:N^s/Real.sqrt lam=a^(-1/6:ℝ):=cubicPacket_sqrt_scale (α:=α) ha hN
  have hP:‖P‖≤C₀*a^(-1/6:ℝ)*w/(1+d)^2:=by
    unfold P cubicWeightedPositiveObserve
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]
    change N^s*w*‖cubicOscIntegral α lam b c δ (cubicBumpComplex δ)‖≤_
    calc
      _≤N^s*w*(C₀/(Real.sqrt lam*(1+d)^2)):=mul_le_mul_of_nonneg_left H₀ (by positivity)
      _=C₀*(N^s/Real.sqrt lam)*w/(1+d)^2:=by field_simp [show Real.sqrt lam≠0 by positivity,show 1+d≠0 by linarith]
      _=_:=by rw [hScale]
  have hQ:‖Q‖≤C₁*a^(-1/6:ℝ)*w*N/(1+d)^2:=by
    unfold Q cubicWeightedPositiveDerivative
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]
    change N^s*w*N*‖cubicOscIntegral α lam b c δ (cubicWeightedDerivAmp lam δ)‖≤_
    calc
      _≤N^s*w*N*(C₁/(Real.sqrt lam*(1+d)^2)):=mul_le_mul_of_nonneg_left H₁ (by positivity)
      _=C₁*(N^s/Real.sqrt lam)*w*N/(1+d)^2:=by field_simp [show Real.sqrt lam≠0 by positivity,show 1+d≠0 by linarith]
      _=_:=by rw [hScale]
  have hC₀':2*C₀*a^(-1/6:ℝ)≤C:=by unfold C;linarith [mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (Real.rpow_nonneg ha.le (-1/6))]
  have hC₁':2*C₁*a^(-1/6:ℝ)≤C:=by unfold C;linarith [mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (Real.rpow_nonneg ha.le (-1/6))]
  change ‖f x‖≤_ ∧ ‖deriv f x‖≤_
  rw [show f x=P+conj P from cubicWeightedPacket_apply hN hlam hh hδ hδ₁ hhN,
    show deriv f x=Q+conj Q from cubicWeightedPacket_deriv hN hlam hh hδ hδ₁ hhN]
  constructor
  · have H:=norm_add_le P (conj P)
    rw [Complex.norm_conj] at H
    exact H.trans ((add_le_add hP hP).trans (by
      change _≤C*w/(1+d)^2
      rw [show C₀*a^(-1/6:ℝ)*w/(1+d)^2+C₀*a^(-1/6:ℝ)*w/(1+d)^2=(2*C₀*a^(-1/6:ℝ))*w/(1+d)^2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀' hW.le) (by positivity)))
  · have H:=norm_add_le Q (conj Q)
    rw [Complex.norm_conj] at H
    exact H.trans ((add_le_add hQ hQ).trans (by
      change _≤C*w*N/(1+d)^2
      rw [show C₁*a^(-1/6:ℝ)*w*N/(1+d)^2+C₁*a^(-1/6:ℝ)*w*N/(1+d)^2=(2*C₁*a^(-1/6:ℝ))*w*N/(1+d)^2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁' hW.le) hN.le) (by positivity)))

end
end R532
