module
public import Gap.Recovery.Section10.ActualPhasePsiAmplitudeHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- The selected physical ψ controls the actual normalized amplitude
without substituting the detector η or an artificial wider source. -/
theorem selected_retained_phase_psi_amplitude
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (Inormal:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      ∀x,‖x‖=Real.sqrt (I k).dim→positiveHeatPrimitive (I k).dim t
        (fun y=>(P.sec10Psi i t y)^2*‖gradS (P.list.f i) y‖^2) x≤ENNReal.ofReal C:=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_phase_psi_heat L j hj c hc hK
  let a:=c j*(1/4:ℝ)^4
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  let C:=(2*(3*K+3))^2+(4*(2*(3*K+3))*(3*K)/a)*massConstant 16+(2*(3*K+3))^2*(14*H)
  refine ⟨C,by dsimp [C];unfold massConstant;positivity,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide Inormal i hi t ht x hx
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  obtain ⟨w,hw,hSupp,hCost⟩:=hHeat I r p Nmin hJ P Iwide i hi ht
  let f:=P.list.f i
  let g:=P.list.b i
  have hab:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.1 (r.smooth k).2.2.1 (fun y hy=>(r.chain k y hy).2.1)
  have hbd:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.2.1 (r.smooth k).2.2.2 (fun y hy=>(r.chain k y hy).2.2)
  have hOrd:∀ᵐy∂weighted (I k).ρ,|r.a k y|+|r.b k y|≤weightedH2Value (p k) (recoverySelectedMajorant I r p k) y:=by
    have h:=(actualAmplitudeMajorant_order hn (p k) (I k).pair (r.scale_pos k) _ _ _ hab hbd).1
    filter_upwards [h,weightedH2Value_smooth_ae (p k) (r.smooth k).2.1,
      weightedH2Value_smooth_ae (p k) (r.smooth k).2.2.1] with y hy hA hB
    rw [←hA,←hB]
    exact hy
  have hAC:=Measure.absolutelyContinuous_of_le_smul (p k).le_weighted
  have hBound:∀ᵐy∂round n,w.value y≠0→|f y|+|g y|≤3*K:=by
    filter_upwards [hw,hAC.ae_le hOrd] with y hy hO hwy
    have hP:P.sec10Psi i t y≠0:=hy ▸ hwy
    have hL:=(activationEnlargement_support hK hP).2.2.2.1
    change weightedH2Value (p k) (recoverySelectedMajorant I r p k) y/amplitudeLevel i<3*K at hL
    change |(amplitudeLevel i)⁻¹*r.a k y|+|(amplitudeLevel i)⁻¹*r.b k y|≤3*K
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le),←mul_add]
    exact ((mul_le_mul_of_nonneg_left hO (inv_nonneg.mpr (amplitudeLevel_pos i).le)).trans_eq
      (by rw [div_eq_mul_inv,mul_comm])).trans hL.le
  have hEq:∀ᵐy∂round n,r.s k*lapS f y= -((I k).ρ y*g y):=(round_support n).mono fun y hy=>by
    have h:=P.list.charge i y hy
    change (I k).ρ y*g y= (-r.s k)*lapS f y at h
    rw [neg_mul] at h
    linarith only [h]
  have hB:=actual_psi_amplitude_heat (P.Q i) (Inormal i hi) ht (by positivity:0≤3*K) hH ha (P.list.f_smooth i) hEq w hSupp hBound hCost x hx
  have he:(fun y=>(P.sec10Psi i t y)^2*‖gradS f y‖^2)=ᵐ[round n] (fun y=>(w.value y)^2*‖gradS f y‖^2):=by
    filter_upwards [hw] with y hy
    rw [hy]
  apply le_trans (le_of_eq (b:=positiveHeatPrimitive n t (fun y=>(w.value y)^2*‖gradS f y‖^2) x) ?_) hB
  unfold positiveHeatPrimitive
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
  rw [heatApply_congr_ae_of_ne_zero (kernel n) hl.1.ne' he]

end YauGap.Recovery
