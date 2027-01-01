module
public import Gap.Recovery.Section10.ActualPhaseOscillatingCutoffCurrent
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryFisherSum
public import Gap.Core.Transport.CutMeasure

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def phaseP31OscillatingY (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim) :=
  sphereBivectorCLM (I k).dim x ((I k).A x (S.phaseOscillatingD φ i t x))

theorem phaseOscillatingD_joint_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (i:ℕ)(hi:i∈P.indices) :
    Measurable (Function.uncurry (S.phaseOscillatingD φ i)) := by
  let n:=(I k).dim
  have hF : Measurable (fun z:ℝ×Amb n=>P.list.f i z.2) :=
    (P.list.f_smooth i).continuous.measurable.comp measurable_snd
  have hw : Measurable (fun z:ℝ×Amb n=>P.phaseWeight i z.1 z.2) := by
    have hh:Measurable (activationWeight K ∘ Function.uncurry (P.ctx i)) :=
      (activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)
    convert hh using 1
    funext z
    simp [RecoveryRetainedSelection.phaseWeight,recoveryWWindow_eq,Function.comp_apply,Function.uncurry]
  have hD:Continuous (deriv (risingCutoff (1/3) (2/3))) :=
    ((show ContDiff ℝ ((∞:ℕ∞ω)+1) (risingCutoff (1/3) (2/3)) by simpa using risingCutoff_smooth (1/3) (2/3)).deriv').continuous
  have hφD:Continuous (deriv φ):=((show ContDiff ℝ ((∞:ℕ∞ω)+1) φ by simpa using hφ).deriv').continuous
  have hAct:Measurable (fun z:ℝ×Amb n=>phaseActivation (P:=P) i z.1 z.2) :=
    (risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp hw
  exact ((hφ.continuous.measurable.comp hF).smul
    ((hD.measurable.comp hw).smul (S.wJets.hdm i hi))).add
    ((hAct.mul (hφD.measurable.comp hF)).smul ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd))

set_option maxHeartbeats 1800000 in
theorem phaseP31Oscillating_source_bound
    (hj:j∈Finset.Icc 2 J)(hK:0<K){φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,|φ x|≤1)
    {N R:ℝ}(hN:0≤N)(hR:0≤R)(hφD:∀x,|deriv φ x|≤N)
    (hRamp:∀w,|deriv (risingCutoff (1/3) (2/3)) w|≤R)
    (i:ℕ)(hi:i∈P.indices) :
    let n:=(I k).dim; let τ:=weighted (I k).ρ;let A:=(I k).A
    let Y:=S.phaseP31OscillatingY φ i
    let v:=c j*(1/4:ℝ)^4
    let E:=fun t=>P.phaseSupportBand i t
    AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod τ)∧
    centralSource (P.Q i) (1/8) 16 T Y∧
    ∀ t∈Ioc 0 T,
      (∫⁻x,‖Y t x‖ₑ^2/ENNReal.ofReal ((P.Q i).weight x)∂τ)≤
        ENNReal.ofReal (2*R^2/v)*(∫⁻x,ENNReal.ofReal ⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ)+
        ENNReal.ofReal (2*N^2/v)*(∫⁻x in E t,ENNReal.ofReal ⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ∂τ) := by
  intro n τ A Y v E
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<r.s k:=r.scale_pos k
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  let D:=S.phaseOscillatingD φ i
  have hSupp {t:ℝ}(ht:t∈Ioc 0 T) : ∀ᵐ x∂τ,P.phaseWeight i t x≤(1/4:ℝ)→D t x=0 :=
    (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le ((S.phaseOscillating_support hφ i hi ht).mono fun x hx hw=>(hx hw).2)
  have hAct {t:ℝ}{x:Amb n}(hw:(1/4:ℝ)<P.phaseWeight i t x):activationWeight K (P.ctx i t x)≠0:=
    (lt_trans (by norm_num:0<(1/4:ℝ)) hw).ne'
  have hE {t:ℝ}{x:Amb n}(hw:(1/4:ℝ)<P.phaseWeight i t x):x∈E t:=by
    obtain ⟨h₀,_,_,_,h₄⟩:=activationWeight_support hK (hAct hw)
    have hA:(P.ctx i t x) 0=r.a k x/amplitudeLevel i:=rfl
    refine ⟨by rw [←hA];exact ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩,?_⟩
    exact ⟨(le_div_iff₀ hs).mp (by change (1/8:ℝ)≤(P.ctx i t x) 4;linarith only [h₄.1]),
      (div_le_iff₀ hs).mp (by change (P.ctx i t x) 4≤(16:ℝ);linarith only [h₄.2])⟩
  have hFloor {t:ℝ}{x:Amb n}(hw:(1/4:ℝ)<P.phaseWeight i t x):v≤(P.Q i).weight x:=by
    have hψ:0<P.sec10Psi i t x:=by
      change 0<activationEnlargement K (P.ctx i t x)
      rw [activationEnlargement_one_of_activation_ne_zero hK (hAct hw)]
      norm_num
    exact (P.sec10Psi_support hj hK i hi t x hψ.ne').2
  refine ⟨eval_measurable _ (bivec_map_continuous (I k).pair.2.1.continuous) D
    (S.phaseOscillatingD_joint_measurable hφ i hi).aestronglyMeasurable,?_,?_⟩
  · filter_upwards [Comparison.ae_time T] with t ht
    filter_upwards [hSupp ht] with x hx hOut
    unfold Y phaseP31OscillatingY
    rw [show S.phaseOscillatingD φ i t x=0 from hx (le_of_not_gt fun hw=>hOut (hE hw).2),map_zero,map_zero]
  · intro t ht
    let F x:=ENNReal.ofReal ⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ
    let G x:=ENNReal.ofReal ⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ
    have hFm:Measurable F:=(((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((I k).pair.2.1.continuous.measurable.prodMk (Measurable.of_uncurry_left (S.wJets.hdm i hi)))).inner
      (Measurable.of_uncurry_left (S.wJets.hdm i hi))).ennreal_ofReal
    have hGm:Measurable G:=(((continuous_fst.clm_apply continuous_snd).comp
      ((I k).pair.2.1.continuous.prodMk (contDiff_gradS (P.list.f_smooth i)).continuous)).inner
      (contDiff_gradS (P.list.f_smooth i)).continuous).measurable.ennreal_ofReal
    change _≤ENNReal.ofReal (2*R^2/v)*(∫⁻x,F x∂τ)+ENNReal.ofReal (2*N^2/v)*(∫⁻x in E t,G x∂τ)
    rw [←lintegral_indicator (P.phaseSupportBand_measurable i t),←lintegral_const_mul _ hFm,
      ←lintegral_const_mul _ (hGm.indicator (P.phaseSupportBand_measurable i t)),
      ←lintegral_add_left (hFm.const_mul _)]
    apply lintegral_mono_ae
    filter_upwards [hSupp ht,(I k).pair.2.2.1.2.1,(I k).pair.2.2.1.2.2.2.1] with x hzero hx hA
    by_cases hw:(1/4:ℝ)<P.phaseWeight i t x
    · rw [indicator_of_mem (hE hw)]
      have hW:=hFloor hw
      have hWp:0<(P.Q i).weight x:=hv.trans_le hW
      have hD := stress_energy_two_term hA.2.2.1 (S.wJets.d i t x) (gradS (P.list.f i) x)
        (φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (P.phaseWeight i t x))
        (phaseOscillating (P:=P) (deriv φ) i t x)
      have hd : D t x =
        (φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (P.phaseWeight i t x)) • S.wJets.d i t x+
        phaseOscillating (P:=P) (deriv φ) i t x • gradS (P.list.f i) x := by simp [D,phaseOscillatingD,phaseActivationD,smul_smul]
      rw [←hd] at hD
      have h1:(φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (P.phaseWeight i t x))^2≤R^2:=by
        rw [←sq_abs,abs_mul]
        exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_le_mul (hφB _) (hRamp _) (abs_nonneg _) zero_le_one) 2).trans_eq (by ring)
      have h2:(phaseOscillating (P:=P) (deriv φ) i t x)^2≤N^2:=by
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (phaseOscillating_bound hφD i t x) 2
      have hD' : ⟪A x (D t x),D t x⟫_ℝ≤2*R^2*⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ+
          2*N^2*⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ := by
        nlinarith only [hD,mul_le_mul_of_nonneg_right h1 (hA.2.2.1 (S.wJets.d i t x)),
          mul_le_mul_of_nonneg_right h2 (hA.2.2.1 (gradS (P.list.f i) x))]
      have hY : ‖Y t x‖^2≤⟪A x (D t x),D t x⟫_ℝ:=bivector_sq hn hx hA _
      rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_div_of_pos hWp,←ENNReal.ofReal_mul (by positivity :0≤2*R^2/v),
        ←ENNReal.ofReal_mul (by positivity :0≤2*N^2/v),←ENNReal.ofReal_add (mul_nonneg (by positivity) (hA.2.2.1 _))
        (mul_nonneg (by positivity) (hA.2.2.1 _))]
      apply ENNReal.ofReal_le_ofReal
      refine (div_le_div_of_nonneg_right (hY.trans hD') hWp.le).trans ?_
      have hPos:=add_nonneg (mul_nonneg (by positivity :0≤2*R^2) (hA.2.2.1 (S.wJets.d i t x))) (mul_nonneg (by positivity :0≤2*N^2) (hA.2.2.1 (gradS (P.list.f i) x)))
      exact (div_le_div_of_nonneg_left hPos hv hW).trans_eq (by ring)
    · have hz := hzero (le_of_not_gt hw)
      unfold Y phaseP31OscillatingY
      rw [show S.phaseOscillatingD φ i t x=0 from hz,map_zero,map_zero]
      have hZ : (‖(0:Amb n ⊗[ℝ] Amb n)‖ₑ:ℝ≥0∞)=0 := by rw [←ofReal_norm,norm_zero,ENNReal.ofReal_zero]
      change ‖(0:Amb n ⊗[ℝ] Amb n)‖ₑ^2 / _ ≤ _
      rw [hZ,zero_pow (by decide : (2:ℕ)≠0),ENNReal.zero_div]
      exact bot_le

end ActualPhaseP18Data
end YauGap.Recovery
