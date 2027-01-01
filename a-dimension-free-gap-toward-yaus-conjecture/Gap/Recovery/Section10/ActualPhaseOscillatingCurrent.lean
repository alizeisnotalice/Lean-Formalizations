module
public import Gap.Recovery.Section10.ActualPhaseOscillatingCutoffCurrent
public import Gap.Recovery.Section10.ActualPhaseSquaredDualBudget
public import Gap.Recovery.Section10.ActualPhaseP27CostLIntegral
public import Gap.Endpoint.WeakGraphCurrentCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data

theorem phase_roundFieldCost_shorter {n:ℕ}(hn:0<n){l t:ℝ}(hl:0<l)(hlt:l≤t)
    {Y:Amb n→Amb n}(hY:ContDiff ℝ ∞ Y):
    roundFieldCost n t Y≤roundFieldCost n l Y:=by
  have hV:Integrable (fun x=>‖Y x‖^2) (round n):=(isotropic_round_stress hn).integrable (hY.continuous.norm.pow 2)
  have hD:Integrable (fun x=>hsSq (covD Y x)) (round n):=(isotropic_round_stress hn).integrable (RankOne.cont_hsSq hY)
  unfold roundFieldCost
  apply integral_mono ((hV.const_mul _).add hD) ((hV.const_mul _).add hD)
  intro x
  exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hl hlt) (sq_nonneg _)) le_rfl

set_option maxHeartbeats 3500000 in
theorem selected_phase_oscillating_current_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
    {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M):
    ∃ Q≥0,∃ R≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1)(hb:b∈Ioc 0 1),
      let n:=(I k).dim; let s:=r.s k; let τ:=weighted (I k).ρ
      let Z:=p27Z (P:=P) i t; let V:=p27Y (P:=P) i t
      let F:=∫x,⟪(I k).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ
      let J₀:=3*(2*(3*Q+N^2)*Z+N^2*s^2*t*V+traceConstant 16*s*b^(49/100:ℝ)*(R*F))
      ∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)) Y)^2≤J₀*roundFieldCost n (b*t) Y:=by
  have hφ':ContDiff ℝ ∞ (deriv φ):=((show ContDiff ℝ ((∞:ℕ∞ω)+1) φ by simpa using hφ).deriv')
  obtain ⟨Q,hQ,hMul⟩:=selected_phase_oscillating_multiplier L j hj c hc hK hφ' hN hM hφD hφDD
  obtain ⟨R₀,hR₀,hRamp⟩:=risingCutoff_deriv_bound (by norm_num:(1/3:ℝ)<2/3)
  let v:=c j*(1/4:ℝ)^4
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  let R:=R₀^2/v
  have hR:0≤R:=by unfold R;positivity
  refine ⟨Q,hQ,R,hR,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ S i hi t b ht ht₁ hb n s τ Z V F J₀ Y hY hTan
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<s:=r.scale_pos k
  let m:=phaseOscillating (P:=P) (deriv φ) i t
  let dm:=S.phaseOscillatingD (deriv φ) i t
  let d₀:=S.phaseCutoffD φ i t
  let f:=P.list.f i
  let E:=P.phaseSupportBand i t
  let l:=b*t
  have hl:0<l:=mul_pos hb.1 ht.1
  have hlt:l≤t:=mul_le_of_le_one_left ht.1.le hb.2
  have hm:VolumeHOne m dm:=S.phaseOscillating_jet hφ' i hi ht
  have hmB:∀ᵐx∂round n,|m x|≤N:=Eventually.of_forall fun x=>phaseOscillating_bound hφD i t x
  have hjJ:j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hSupp:∀ᵐx∂round n,x∉E→m x=0∧dm x=0:=by
    filter_upwards [S.phaseOscillating_support hφ' i hi ht] with x hx hOut
    apply hx
    by_contra! hW
    have hW' : activationWeight K (P.ctx i t x)≠0:=(lt_trans (by norm_num:0<(1/4:ℝ)) hW).ne'
    obtain ⟨h₀,_,_,_,h₄⟩:=activationWeight_support hK hW'
    apply hOut
    have hA:(P.ctx i t x) 0=r.a k x/amplitudeLevel i:=rfl
    refine ⟨by rw [←hA];exact ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩,?_⟩
    exact ⟨(le_div_iff₀ hs).mp (by change (1/8:ℝ)≤(P.ctx i t x) 4;linarith only [h₄.1]),
      (div_le_iff₀ hs).mp (by change (P.ctx i t x) 4≤(16:ℝ);linarith only [h₄.2])⟩
  have hMulY:= (hMul I r p Nmin hJ P IW IN S i hi ht ht₁ Y hY hTan).trans
    (mul_le_mul_of_nonneg_left (phase_roundFieldCost_shorter hn hl hlt hY) hQ)
  have hf:ContDiff ℝ ∞ f:=P.list.f_smooth i
  have hfJet:VolumeHOne f (gradS f):=by
    refine ⟨memLp_roundSupport (round_support n) hf.continuous,memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous,fun _=>f,fun _=>hf,?_,?_⟩ <;> simp
  have hLead:=weak_graph_current_multiplier_local_cost hn (I k).pair hs.le hl hN hQ
    (P.phasePredecessor i) hfJet (P.phasePredecessor_charge i) hm hmB E (P.phaseSupportBand_measurable i t) hSupp hY hTan hMulY
  obtain ⟨hd₀,hBand,hZero,hFisher,hFbound⟩:=S.phaseCutoff_fisher_row hjJ hK hφ.continuous hφB hR₀ hRamp i hi ht
  let JF:=∫x,currentFisher (I k).A d₀ (P.Q i).weight x∂τ
  have hRest:=common_weak_current_dual (IN i hi) ht hb hd₀.aestronglyMeasurable hBand hZero hFisher Y hY hTan
  have hRank:RankOne.hOne l Y=Real.sqrt (roundFieldCost n l Y):=by
    unfold RankOne.hOne roundFieldCost
    have hYD:Integrable (fun x=>hsSq (covD Y x)) (round n):=(isotropic_round_stress hn).integrable (RankOne.cont_hsSq hY)
    have hYI:Integrable (fun x=>‖Y x‖^2) (round n):=(isotropic_round_stress hn).integrable (hY.continuous.norm.pow 2)
    rw [integral_add (hYI.const_mul l⁻¹) hYD,integral_const_mul,add_comm]
  rw [hRank] at hRest
  have hd:MemLp d₀ 2 (round n):=memLp_round_bdd_smul (hφ.continuous.comp hf.continuous).aestronglyMeasurable (S.phaseActivation_jet i hi ht).2.1 (Eventually.of_forall fun _=>hφB _)
  have hmGrad:MemLp (fun x=>m x • gradS f x) 2 (round n):=memLp_round_bdd_smul
    (phaseOscillating_measurable hφ'.continuous.measurable i t).aestronglyMeasurable hfJet.2.1 hmB
  have he: S.phaseOscillatingD φ i t=d₀+(fun x=>m x • gradS f x):=rfl
  have hPair:roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A (fun x=>m x • gradS f x)) Y=
      ∫x,m x*⟪(I k).ρ x • (I k).A x (gradS f x),Y x⟫_ℝ∂round n:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by simp only [weakChargeCurrent,map_smul,smul_comm ((I k).ρ x) (m x),real_inner_smul_left]
  have hZ:0≤Z:=integral_nonneg fun _=>sq_nonneg _
  have hV:0≤V:=integral_nonneg fun _=>sq_nonneg _
  have hPSD:∀ᵐx∂τ,∀z:Amb n,0≤⟪(I k).A x z,z⟫_ℝ:=(I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1
  have hF:0≤F:=integral_nonneg_of_ae (hPSD.mono fun x hx=>hx _)
  have hJF:0≤JF:=integral_nonneg_of_ae (hPSD.mono fun x hx=>div_nonneg (hx _) (((P.Q i).weight_bounded hs.le).1 x))
  have hCost:0≤roundFieldCost n l Y:=integral_nonneg fun x=>add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _)) (sq_nonneg _)
  apply nonoscillatory_current_squared_budget hN hQ hs.le ht.1.le hb hZ hV (mul_nonneg hR hF) hCost
  rw [he,weakCurrentPair_add (p k) (I k).pair hd hmGrad hY.continuous,hPair]
  have hTc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hB:Real.sqrt (traceConstant 16*s*b^(49/100:ℝ)*JF)≤Real.sqrt (traceConstant 16*s*b^(49/100:ℝ)*(R*F)):=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hFbound (mul_nonneg (mul_nonneg hTc hs.le) (Real.rpow_nonneg hb.1.le _)))
  have hA:Real.sqrt (2*(Q+N^2))*Real.sqrt Z≤Real.sqrt (2*(3*Q+N^2))*Real.sqrt Z:=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add hRest hLead).trans ?_)
  change Real.sqrt (traceConstant 16*s*b^(49/100:ℝ)*JF)*Real.sqrt (roundFieldCost n l Y)+
    (Real.sqrt (2*(Q+N^2))*Real.sqrt Z+s*N*Real.sqrt l*Real.sqrt V)*Real.sqrt (roundFieldCost n l Y)≤_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [hA,hB]
end YauGap.Recovery
