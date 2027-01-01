module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryJet
public import Gap.Recovery.ActualRecoveryP17Multiplier
public import Gap.Endpoint.PositivePrimitiveAlgebra

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- General integrable five-term source inequality for a true pair of
physical cutoff jets, specialized below to the actual ψ,w. -/
theorem nonosc_gradient_heat_bound {n:ℕ}(hn:0<n){t C₀ C₁:ℝ}(hC₀:0≤C₀)(hC₁:0≤C₁)
    {d p w:Amb n→Amb n}(hd:MemLp d 2 (round n))(hp:MemLp p 2 (round n))(hw:MemLp w 2 (round n))
    (hDom:∀x,‖d x‖^2≤2*‖p x‖^2+8*‖w x‖^2)
    (hP:∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t (fun y=>‖p y‖^2) x≤ENNReal.ofReal C₀)
    (hW:∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t (fun y=>‖w y‖^2) x≤ENNReal.ofReal C₁):
    ∀x,‖x‖=Real.sqrt n→positiveHeatPrimitive n t (fun y=>‖d y‖^2) x≤ENNReal.ofReal (2*C₀+8*C₁):=by
  intro x hx
  let F:Amb n→ℝ:=(2:ℝ) • (fun y=>‖p y‖^2)
  let G:Amb n→ℝ:=(8:ℝ) • (fun y=>‖w y‖^2)
  have hF:Integrable F (round n):=(hp.integrable_norm_pow (p:=2) (by norm_num)).const_mul 2
  have hG:Integrable G (round n):=(hw.integrable_norm_pow (p:=2) (by norm_num)).const_mul 8
  have hF₀:∀ᵐy∂round n,0≤F y:=Eventually.of_forall fun y=>mul_nonneg (by norm_num) (sq_nonneg _)
  have hG₀:∀ᵐy∂round n,0≤G y:=Eventually.of_forall fun y=>mul_nonneg (by norm_num) (sq_nonneg _)
  apply (positiveHeatPrimitive_mono_source hn hx (hd.integrable_norm_pow (p:=2) (by norm_num)) (hF.add hG)
      (Eventually.of_forall hDom)).trans
  rw [positiveHeatPrimitive_add hn hx hF hG hF₀ hG₀]
  unfold F G
  rw [positiveHeatPrimitive_smul n (by norm_num:(0:ℝ)≤2),positiveHeatPrimitive_smul n (by norm_num:(0:ℝ)≤8),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤8)]
  exact add_le_add (mul_le_mul' le_rfl (hP x hx)) (mul_le_mul' le_rfl (hW x hx))

/-- Uniform nonoscillatory V₀ derivative and m₀ ∇f local heat costs on
all actual P18 rows; the true m₀ gradient is used, not an assumed one. -/
theorem selected_retained_nonoscillatory_heat
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C₀≥0,∃ C₁≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (Inormal:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      ∀x,‖x‖=Real.sqrt (I k).dim→
      positiveHeatPrimitive (I k).dim t (fun y=>‖S.nonoscGradient i t y‖^2) x≤ENNReal.ofReal C₀∧
      positiveHeatPrimitive (I k).dim t (fun y=>(ActualPhaseP18Data.nonoscMarker (P:=P) i t y)^2*‖gradS (P.list.f i) y‖^2) x≤ENNReal.ofReal C₁:=by
  obtain ⟨H,hH,hW⟩:=selected_retained_marker_heat_base L j hj c hc hK
  obtain ⟨G,hG,hP⟩:=selected_retained_phase_psi_heat L j hj c hc hK
  obtain ⟨A,hA,hAmp⟩:=selected_retained_phase_psi_amplitude L j hj c hc hK
  refine ⟨2*G+8*H,by positivity,4*A,by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide Inormal δ C hδ S i hi t ht x hx
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  obtain ⟨w,hw,_,hWcost⟩:=hW I r p Nmin hJ P Inormal i hi ht
  obtain ⟨ψ,hψ,_,hPcost⟩:=hP I r p Nmin hJ P Iwide i hi ht
  have hwJ:VolumeHOne (P.sec10w i t) (S.wJets.d i t):=by
    change VolumeHOne (fun y=>activationWeight K (P.ctx i t y)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hψJ:VolumeHOne (P.sec10Psi i t) (S.ψJets.d i t):=by
    change VolumeHOne (fun y=>activationEnlargement K (P.ctx i t y)) _
    simpa only [phasePsiWindow_eq] using S.ψJets.hJet i hi t ht
  have hD:=S.nonoscMarker_jet i hi ht
  refine ⟨nonosc_gradient_heat_bound hn hG hH hD.2.1 hψJ.2.1 hwJ.2.1
    (S.nonoscGradient_point i t) (actual_recovery_eta_gradient_primitive hn ψ hψJ hψ hPcost)
    (actual_recovery_eta_gradient_primitive hn w hwJ hw hWcost) x hx,?_⟩
  let f:=P.list.f i
  let m:=ActualPhaseP18Data.nonoscMarker (P:=P) i t
  have hm:Measurable m:=by
    unfold m ActualPhaseP18Data.nonoscMarker
    exact (P.sec10Psi_measurable i t).add (((activationWeight_smooth K).continuous.measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i))).pow_const 2)
  have hf:=P.list.f_smooth i
  have hGrad:Integrable (fun y=>‖gradS f y‖^2) (round n):=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).integrable_norm_pow (p:=2) (by norm_num)
  have hψB:∀y,P.sec10Psi i t y∈Icc 0 1:=fun y=>activationEnlargement_between K (P.ctx i t y)
  have hB:∀y,0≤m y∧m y≤2*P.sec10Psi i t y:=ActualPhaseP18Data.nonoscMarker_bounds hK i t
  have hmB:∀y,m y≤2:=fun y=>(hB y).2.trans (by linarith only [(hψB y).2])
  have hIntM:Integrable (fun y=>(m y)^2*‖gradS f y‖^2) (round n):=hGrad.bdd_mul
    (hm.pow_const 2).aestronglyMeasurable (c:=4) (Eventually.of_forall fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact (pow_le_pow_left₀ (hB y).1 (hmB y) 2).trans_eq (by norm_num))
  have hIntP:Integrable (fun y=>(P.sec10Psi i t y)^2*‖gradS f y‖^2) (round n):=hGrad.bdd_mul
    ((P.sec10Psi_measurable i t).pow_const 2).aestronglyMeasurable (c:=1) (Eventually.of_forall fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (hψB y).1 (hψB y).2)
  have hDom:∀ᵐy∂round n,m y^2*‖gradS f y‖^2≤(4:ℝ) • ((fun y=>(P.sec10Psi i t y)^2*‖gradS f y‖^2) y):=Eventually.of_forall fun y=>by
    have H:=pow_le_pow_left₀ (hB y).1 (hB y).2 2
    change _≤4*((P.sec10Psi i t y)^2*‖gradS f y‖^2)
    exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (by ring)
  apply (positiveHeatPrimitive_mono_source hn hx hIntM (hIntP.const_mul 4) hDom).trans
  change positiveHeatPrimitive n t ((4:ℝ) • (fun y=>(P.sec10Psi i t y)^2*‖gradS f y‖^2)) x≤_
  rw [positiveHeatPrimitive_smul n (by norm_num:(0:ℝ)≤4),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤4)]
  exact mul_le_mul' le_rfl (hAmp I r p Nmin hJ P Iwide Inormal i hi ht x hx)

end YauGap.Recovery
