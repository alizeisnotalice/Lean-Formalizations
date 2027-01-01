module
public import Gap.Recovery.Section10.ActualRetainedMarkerJets
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryJet
public import Gap.Endpoint.ActualResidualDualBudget
public import Gap.Recovery.ActualRecoveryM27CurrentCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

theorem positiveHeatPrimitive_ae_eq {n:ℕ}{f g:Amb n→ℝ}(h:f=ᵐ[round n]g)(t:ℝ)(x:Amb n):
    positiveHeatPrimitive n t f x=positiveHeatPrimitive n t g x:=by
  unfold positiveHeatPrimitive
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with v hv
  rw [heatApply_congr_ae_of_ne_zero (kernel n) hv.1.ne' h]

/-- P19's actual residual and first-jet heat budgets give the physical
multiplier F+w (not an assumed approximation of F or w). -/
theorem selected_actual_residual_multiplier
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ H≥0, ∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      let n:=(I k).dim
      let U:=S.second.domain i t
      let w:=P.sec10w i t
      let dw:=S.wJets.d i t
      let m:=roundH2Value U+w
      let dm:=roundH2Gradient U+dw
      VolumeHOne w dw ∧ VolumeHOne m dm ∧
      (∀ᵐx∂round n,|m x|≤2) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>(I k).ρ y*(roundH2Value U y-w y)^2) x≤
        ENNReal.ofReal (H*δ*r.s k))∧
      (∀ η:Amb n→ℝ,ContDiff ℝ ∞ η→
        (∫x,η x^2*‖dm x‖^2∂round n)≤(10*H/(1-Real.exp (-1)))*(∫x,t⁻¹*η x^2+‖gradS η x‖^2∂round n)):=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_jets L j hj c hc hK
  refine ⟨H,hH,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S i hi t ht n U w dw m dm
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let W:=S.second.W i t
  have hW:W=ᵐ[weighted (I k).ρ] w:=by
    change W=ᵐ[weighted (I k).ρ] (fun x=>activationWeight K (P.ctx i t x))
    exact (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨A,hA,hI,hF,hCost⟩:=hHeat I r p Nmin hJ P IN i hi ht W hW hδ
  have hw:VolumeHOne w dw:=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hU:VolumeHOne (roundH2Value U) (roundH2Gradient U):=roundDomain_volumeHOne U
  have hM:VolumeHOne m dm:=volumeHOne_add hU hw
  have hwB:∀ᵐ x∂round n,w x∈Icc 0 1:=Eventually.of_forall fun x=>activationWeight_le_one K (P.ctx i t x)
  have hmB:∀ᵐx∂round n,|m x|≤2:=by
    filter_upwards [hwB,hF] with x hx hy
    change |roundH2Value U x+w x|≤2
    change roundH2Value U x∈Icc 0 1 at hy
    rw [abs_of_nonneg (add_nonneg hy.1 hx.1)]
    linarith only [hx.2,hy.2]
  have hDA:=recovery_volumeHOne_gradient_unique hn hw (volumeHOne_congr_ae A.weak.jet hA EventuallyEq.rfl)
  have hRes:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>(I k).ρ y*(roundH2Value U y-w y)^2) x≤ENNReal.ofReal (H*δ*r.s k):=by
    filter_upwards [round_support n] with x hx
    let V y:=(I k).ρ y*(roundH2Value U y-A.value y)^2/r.s k
    have he:(fun y=>(I k).ρ y*(roundH2Value U y-w y)^2)=ᵐ[round n] (r.s k) • V:=by
      filter_upwards [hA] with y hy
      change A.value y=w y at hy
      simp only [Pi.smul_apply,smul_eq_mul,V,hy]
      field_simp [(r.scale_pos k).ne']
    rw [positiveHeatPrimitive_ae_eq he,positiveHeatPrimitive_smul n (r.scale_pos k).le]
    exact (mul_le_mul' le_rfl (hCost x hx).2.1).trans_eq (by rw [←ENNReal.ofReal_mul (r.scale_pos k).le];congr 1;ring)
  have hGdw:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖dw y‖^2) x≤ENNReal.ofReal H:=by
    filter_upwards [round_support n] with x hx
    rw [positiveHeatPrimitive_ae_eq (hDA.mono fun _ hy=>by rw [hy])]
    exact (hCost x hx).2.2.2.1
  have hGF:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖roundH2Gradient U y‖^2) x≤ENNReal.ofReal (4*H):=
    (round_support n).mono fun x hx=>(hCost x hx).2.2.2.2.1
  refine ⟨hw,hM,hmB,hRes,?_⟩
  intro η hη
  have hIdw:=hw.2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hIF:=hU.2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hIm:=hM.2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hDom:∀ᵐy∂round n,‖dm y‖^2≤2*(‖roundH2Gradient U y‖^2+‖dw y‖^2):=Eventually.of_forall fun y=>by
    change ‖roundH2Gradient U y+dw y‖^2≤_
    have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (roundH2Gradient U y) (dw y)) 2
    nlinarith only [h,sq_nonneg (‖roundH2Gradient U y‖-‖dw y‖)]
  have hP:∀ᵐx∂round n,positiveHeatPrimitive n t (fun y=>‖dm y‖^2) x≤ENNReal.ofReal (10*H):=by
    filter_upwards [hGdw,hGF,round_support n] with x hx hy hs
    apply (positiveHeatPrimitive_mono_source hn hs hIm ((hIF.add hIdw).const_mul 2) hDom).trans
    change positiveHeatPrimitive n t ((2:ℝ) • ((fun y=>‖roundH2Gradient U y‖^2)+(fun y=>‖dw y‖^2))) x≤_
    rw [positiveHeatPrimitive_smul n (by norm_num),positiveHeatPrimitive_add hn hs hIF hIdw
      (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _=>sq_nonneg _)]
    apply (mul_le_mul' le_rfl (add_le_add hy hx)).trans_eq
    rw [←ENNReal.ofReal_add (by positivity) hH,←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
  simpa only [mul_comm (η _ ^2)] using round_positive_trace_integrable hn hIm
    (Eventually.of_forall fun _=>sq_nonneg _) hη ht.1 (mul_nonneg (by norm_num) hH) hP

end YauGap.Recovery
