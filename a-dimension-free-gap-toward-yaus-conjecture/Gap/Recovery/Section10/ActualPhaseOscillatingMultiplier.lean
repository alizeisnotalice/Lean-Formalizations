module
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryHeat
public import Gap.Endpoint.TangentMultiplier

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data

set_option maxHeartbeats 2500000 in
theorem selected_phase_oscillating_multiplier
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){M N:ℝ}(hM:0≤M)(hN:0≤N)
      (hφB:∀v,|φ v|≤M)(hφD:∀v,|deriv φ v|≤N),
    ∃ C₀≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1)
      (Y:Amb (I k).dim→Amb (I k).dim)(hY:ContDiff ℝ ∞ Y)
      (hTan:∀x,‖x‖=Real.sqrt (I k).dim→⟪Y x,x⟫_ℝ=0),
      (∫x,‖S.phaseOscillatingD φ i t x‖^2*‖Y x‖^2∂round (I k).dim)≤
        C₀*roundFieldCost (I k).dim t Y:=by
  intro φ hφ M N hM hN hφB hφD
  obtain ⟨R,hR,hRamp⟩:=risingCutoff_deriv_bound (by norm_num:(1/3:ℝ)<2/3)
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_base L j hj c hc hK
  obtain ⟨A,hA,hAmp⟩:=selected_retained_phase_psi_amplitude L j hj c hc hK
  let U:=2*(M^2*R^2*H+N^2*A)
  have hU:0≤U:=by unfold U;positivity
  have hExp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨3*(U/(1-Real.exp (-1))),by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ S i hi t ht ht₁ Y hY hTan
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let F:=fun y=>‖S.phaseOscillatingD φ i t y‖^2
  let Fw:=fun y=>‖S.wJets.d i t y‖^2
  let Fa:=fun y=>(P.sec10Psi i t y)^2*‖gradS (P.list.f i) y‖^2
  have hFw:Integrable Fw (round n):=(S.wJets.hJet i hi t ht).2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hFa:Integrable Fa (round n):=by
    have hm:= (memLp_roundSupport (round_support n) (contDiff_gradS (P.list.f_smooth i)).continuous).integrable_norm_pow (p:=2) (by norm_num)
    exact hm.bdd_mul ((P.sec10Psi_measurable i t).pow_const 2).aestronglyMeasurable (c:=1)
      (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (activationEnlargement_between K _).1 (activationEnlargement_between K _).2)
  have hF:Integrable F (round n):=(S.phaseOscillating_jet hφ i hi ht).2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hBound:∀y,F y≤(2*(M^2*R^2)) * Fw y+(2*N^2)*Fa y:=by
    intro x
    let u:=φ (P.list.f i x) • S.phaseActivationD i t x
    let v:=phaseOscillating (P:=P) (deriv φ) i t x • gradS (P.list.f i) x
    have hu:‖u‖^2≤M^2*R^2*Fw x:=by
      unfold u phaseActivationD Fw
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (hφB _) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hRamp _) 2) (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hw:0≤phaseActivation (P:=P) i t x:=risingCutoff_nonneg _ _ _
    have hwψ:phaseActivation (P:=P) i t x≤P.sec10Psi i t x:=by
      by_cases hz:activationWeight K (P.ctx i t x)=0
      · change risingCutoff (1/3) (2/3) (activationWeight K (P.ctx i t x))≤_
        rw [hz,risingCutoff_zero (by norm_num) (by norm_num)]
        exact (activationEnlargement_between K _).1
      · change risingCutoff (1/3) (2/3) (activationWeight K (P.ctx i t x))≤activationEnlargement K (P.ctx i t x)
        rw [activationEnlargement_one_of_activation_ne_zero hK hz]
        exact risingCutoff_le_one _ _ _
    have hv:‖v‖^2≤N^2*Fa x:=by
      unfold v phaseOscillating Fa
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,mul_pow,mul_pow]
      have ha:=pow_le_pow_left₀ hw hwψ 2
      have hb:|deriv φ (P.list.f i x)|^2≤N^2:=pow_le_pow_left₀ (abs_nonneg _) (hφD _) 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
    have ht:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    change ‖u+v‖^2≤_
    nlinarith only [ht,hu,hv,sq_nonneg (‖u‖-‖v‖)]
  obtain ⟨w,hw,_,hW⟩:=hHeat I r p Nmin hJ P IN i hi ht
  have hwJ:VolumeHOne (P.sec10w i t) (S.wJets.d i t):=by
    change VolumeHOne (fun y=>activationWeight K (P.ctx i t y)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hFwP:=actual_recovery_eta_gradient_primitive hn w hwJ hw hW
  have hFaP:=hAmp I r p Nmin hJ P IW IN i hi ht
  have hFP:∀ᵐx∂round n,positiveHeatPrimitive n t F x≤ENNReal.ofReal U:=by
    filter_upwards [round_support n] with x hx
    let W:Amb n→ℝ:=(2*(M^2*R^2)) • Fw
    let Z:Amb n→ℝ:=(2*N^2) • Fa
    have hWi:Integrable W (round n):=hFw.const_mul _
    have hZi:Integrable Z (round n):=hFa.const_mul _
    have hW₀:0≤ᵐ[round n] W:=Eventually.of_forall fun _=>by unfold W Fw;simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul];positivity
    have hZ₀:0≤ᵐ[round n] Z:=Eventually.of_forall fun _=>by unfold Z Fa;simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul];positivity
    refine (positiveHeatPrimitive_mono_source hn hx hF (hWi.add hZi) (Eventually.of_forall hBound)).trans ?_
    rw [positiveHeatPrimitive_add hn hx hWi hZi hW₀ hZ₀]
    unfold W Z
    rw [positiveHeatPrimitive_smul n (by positivity:0≤2*(M^2*R^2)),positiveHeatPrimitive_smul n (by positivity:0≤2*N^2)]
    refine (add_le_add (mul_le_mul' le_rfl (hFwP x hx)) (mul_le_mul' le_rfl (hFaP x hx))).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity:0≤2*(M^2*R^2)),←ENNReal.ofReal_mul (by positivity:0≤2*N^2),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold U
    ring
  exact round_integrable_multiplier_to_tangent hn ht.1 ht₁ (div_nonneg hU hExp.le) hF
    (fun q hq=>round_positive_trace_integrable hn hF (Eventually.of_forall fun _=>sq_nonneg _) hq ht.1 hU hFP)
    hY hTan
end YauGap.Recovery
