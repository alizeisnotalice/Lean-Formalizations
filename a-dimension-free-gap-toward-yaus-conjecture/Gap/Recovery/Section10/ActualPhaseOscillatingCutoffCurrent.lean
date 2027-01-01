module
public import Gap.Recovery.Section10.ActualPhaseOscillatingMultiplier
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def phaseCutoffD (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  φ (P.list.f i x) • S.phaseActivationD i t x

set_option maxHeartbeats 2500000 in
theorem phaseCutoff_fisher_row
    (hj:j∈Finset.Icc 2 J)(hK:0<K){φ:ℝ→ℝ}(hφ:Continuous φ)(hφB:∀y,|φ y|≤1)
    {R:ℝ}(hR:0≤R)(hRamp:∀w,|deriv (risingCutoff (1/3) (2/3)) w|≤R)
    (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    let n:=(I k).dim; let τ:=weighted (I k).ρ; let A:=(I k).A
    let d:=S.phaseCutoffD φ i t
    let W:=(P.Q i).weight
    let v:=c j*(1/4:ℝ)^4
    MemLp d 2 τ ∧
    (∀ᵐx∂τ,x∉centralBand (1/8) 16 (r.s k) (P.Q i).scale t→d x=0)∧
    (∀ᵐx∂τ,W x=0→d x=0) ∧
    Integrable (currentFisher A d W) τ ∧
    (∫x,currentFisher A d W x∂τ)≤(R^2/v)*(∫x,⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ):=by
  intro n τ A d W v
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hAC:=Measure.absolutelyContinuous_of_le_smul (p k).weighted_le
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  have hdw:= (S.wJets.hJet i hi t ht).2.1
  have ha:=S.phaseActivation_jet i hi ht
  have hDm:=volumeHOne_gradient_zero_on_value_zero hn ha (phaseActivation_measurable (P:=P) i t)
  have hd:MemLp d 2 (round n):=memLp_round_bdd_smul (hφ.comp (P.list.f_smooth i).continuous).aestronglyMeasurable
    ha.2.1 (Eventually.of_forall fun x=>hφB _)
  have hd':MemLp d 2 τ:=(hd.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hZ:∀ᵐx∂τ,P.sec10Psi i t x=0→d x=0:=by
    filter_upwards [hAC.ae_le hDm] with x hx hp
    have he:activationWeight K (P.ctx i t x)=0:=by
      by_contra hnz
      have hh:=activationEnlargement_one_of_activation_ne_zero hK hnz
      change activationEnlargement K (P.ctx i t x)=0 at hp
      rw [hh] at hp
      norm_num at hp
    have hz:phaseActivation (P:=P) i t x=0:=by
      unfold phaseActivation activatedFactor
      rw [he,risingCutoff_zero (by norm_num) (by norm_num)]
    unfold d phaseCutoffD
    rw [hx hz,smul_zero]
  have hSupp:∀ᵐx∂τ,x∉centralBand (1/8) 16 (r.s k) (P.Q i).scale t→d x=0:=by
    filter_upwards [hZ] with x hx hb
    apply hx
    by_contra he
    exact hb (P.sec10Psi_support hj hK i hi t x he).1
  have hZero:∀ᵐx∂τ,W x=0→d x=0:=by
    filter_upwards [hZ] with x hx hw
    apply hx
    by_contra he
    exact (not_le_of_gt hv) ((P.sec10Psi_support hj hK i hi t x he).2.trans_eq hw)
  let e x:=⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ
  have hEi:Integrable e τ:=weak_stress_energy_integrable (I k).pair ((hdw.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le)
  have hPSD:∀ᵐx∂τ,∀z:Amb n,0≤⟪A x z,z⟫_ℝ:=(I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1
  have hQ₀:∀ᵐx∂τ,0≤currentFisher A d W x:=hPSD.mono fun x hx=>div_nonneg (hx _) (((P.Q i).weight_bounded (r.scale_pos k).le).1 x)
  have hDom:∀ᵐx∂τ,currentFisher A d W x≤(R^2/v)*e x:=by
    filter_upwards [hPSD,hZ] with x hx hz
    by_cases hp:P.sec10Psi i t x=0
    · unfold currentFisher
      rw [hz hp,map_zero,inner_zero_left,zero_div]
      exact mul_nonneg (div_nonneg (sq_nonneg _) hv.le) (hx _)
    · have hW:= (P.sec10Psi_support hj hK i hi t x hp).2
      have he:0≤e x:=hx _
      let a:=φ (P.list.f i x)
      let b:=deriv (risingCutoff (1/3) (2/3)) (P.phaseWeight i t x)
      have ha:a^2≤1:=by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (hφB _)
      have hb:b^2≤R^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hRamp _) 2
      change ⟪A x (a • (b • S.wJets.d i t x)),a • (b • S.wJets.d i t x)⟫_ℝ/W x≤_
      rw [smul_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
      have hAB:(a*b)^2≤R^2:=by rw [mul_pow];exact (mul_le_mul ha hb (sq_nonneg _) zero_le_one).trans_eq (by ring)
      have hB:(a*b)*(a*b*e x)≤R^2*e x:=by nlinarith only [mul_le_mul_of_nonneg_right hAB he]
      exact ((div_le_div_of_nonneg_right hB (hv.le.trans hW)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) he) hv hW)).trans_eq (by ring)
  have hm: AEStronglyMeasurable (currentFisher A d W) τ:=by
    have hA:Measurable A:=(I k).pair.2.1.continuous.measurable
    have hD:=hd'.aestronglyMeasurable.aemeasurable
    have hAx: AEMeasurable (fun x=>A x (d x)) τ:=
      (continuous_fst.clm_apply continuous_snd).measurable.comp_aemeasurable (hA.aemeasurable.prodMk hD)
    exact ((hAx.inner hD).div ((P.Q i).weight_bounded (r.scale_pos k).le).2.1.aemeasurable).aestronglyMeasurable
  have hI:Integrable (currentFisher A d W) τ:=(hEi.const_mul (R^2/v)).mono' hm (hDom.and hQ₀ |>.mono fun x hx=>by rw [Real.norm_of_nonneg hx.2];exact hx.1)
  refine ⟨hd',hSupp,hZero,hI,?_⟩
  simpa only [integral_const_mul,e] using integral_mono_ae hI (hEi.const_mul (R^2/v)) hDom
end ActualPhaseP18Data
end YauGap.Recovery
