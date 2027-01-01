module
public import Gap.Recovery.Section10.ActualPhaseResidualDual
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def residualJ (i:ℕ)(t:ℝ):ℝ:=
  let dw:=S.wJets.d i t
  let dm:=roundH2Gradient (S.second.domain i t)+dw
  r.s k*(∫x,‖dw x‖^2∂round (I k).dim)+(∫x,⟪(I k).A x (dw x),dw x⟫_ℝ∂weighted (I k).ρ)+
    (∫x,⟪(I k).A x (dm x),dm x⟫_ℝ∂weighted (I k).ρ)

theorem residualJ_nonneg (i:ℕ)(t:ℝ):0≤S.residualJ i t:=by
  unfold residualJ
  refine add_nonneg (add_nonneg (mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _)) ?_) ?_
  · exact integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
  · exact integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)

/-- The residual budget J is wholly paid by the actual P18 form norm.
The pointwise integral inequality uses PSD expansion, not an assumed
regularity improvement from the second marker. -/
theorem residualJ_form_row (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (S.residualJ i t)≤3*S.wJets.formCost i t+2*S.second.formCost i t:=by
  let n:=(I k).dim
  let A:=(I k).A
  let τ:=weighted (I k).ρ
  let U:=S.second.domain i t
  let dw:=S.wJets.d i t
  let dF:=roundH2Gradient U
  let dm:=dF+dw
  have hw:VolumeHOne (P.phaseWeight i t) dw:=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hF:=roundDomain_volumeHOne U
  have hDw:MemLp dw 2 τ:=(hw.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hDF:MemLp dF 2 τ:=(hF.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hdm:MemLp dm 2 τ:=hDF.add hDw
  have hIw:=weak_stress_energy_integrable (I k).pair hDw
  have hIF:=weak_stress_energy_integrable (I k).pair hDF
  have hIm:=weak_stress_energy_integrable (I k).pair hdm
  have hP(g:Amb n→Amb n):∀ᵐx∂τ,0≤⟪A x (g x),g x⟫_ℝ:=(I k).pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _
  have hSum: (∫x,⟪A x (dm x),dm x⟫_ℝ∂τ)≤
      2*(∫x,⟪A x (dF x),dF x⟫_ℝ∂τ)+2*(∫x,⟪A x (dw x),dw x⟫_ℝ∂τ):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hIF.const_mul _) (hIw.const_mul _)]
    apply integral_mono_ae hIm ((hIF.const_mul _).add (hIw.const_mul _))
    filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
    simpa only [dm,Pi.add_apply,one_smul,one_pow,mul_one] using stress_energy_two_term hx.2.2.1 (dF x) (dw x) 1 1
  have hV:0≤r.s k*(∫x,‖dw x‖^2∂round n):=mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _)
  have hW:0≤(∫x,⟪A x (dw x),dw x⟫_ℝ∂τ):=integral_nonneg_of_ae (hP _)
  have hG:0≤(∫x,⟪A x (dF x),dF x⟫_ℝ∂τ):=integral_nonneg_of_ae (hP _)
  have hJ:S.residualJ i t≤3*(r.s k*(∫x,‖dw x‖^2∂round n)+(∫x,⟪A x (dw x),dw x⟫_ℝ∂τ))+
      2*(∫x,⟪A x (dF x),dF x⟫_ℝ∂τ):=by
    unfold residualJ
    change _+_+(∫x,⟪A x (dm x),dm x⟫_ℝ∂τ)≤_
    linarith only [hSum,hV,hW]
  apply (ENNReal.ofReal_le_ofReal hJ).trans
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg hV hW)) (mul_nonneg (by norm_num) hG),
    ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),
    ENNReal.ofReal_add hV hW]
  rw [show ENNReal.ofReal 3=(3:ℝ≥0∞) by norm_num,show ENNReal.ofReal 2=(2:ℝ≥0∞) by norm_num]
  apply add_le_add
  · apply mul_le_mul' le_rfl
    unfold ActualPhaseWindowJets.formCost
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hw.2.1.integrable_norm_pow (p:=2) (by norm_num)|>.const_mul _)
      (Eventually.of_forall fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hIw (hP _)]
    rw [add_assoc]
    exact le_add_of_nonneg_left bot_le
  · apply mul_le_mul' le_rfl
    have he:(∫x,⟪A x (dF x),dF x⟫_ℝ∂τ)=physicalJetEnergy (I k).ρ A (I k).pair.1.continuous (I k).pair.2.1.continuous dF:=by
      rw [physicalJetEnergy_eq_integral,weighted_integral_eq_mul (I k).pair]
    rw [he]
    unfold ActualPhaseSecondMarkerData.formCost
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _)))

end ActualPhaseP18Data
end YauGap.Recovery
