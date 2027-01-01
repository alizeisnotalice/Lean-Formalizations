module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryHeat
public import Gap.Endpoint.PhaseNormalizedMultiplier

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Actual nonoscillatory quotient m₀/f, with fixed physical scalar
multiplier. The gradient is the genuine weak derivative, and support
is the same true enlarged ψ support; no projection property assumed. -/
theorem selected_nonoscillatory_ratio
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ N≥0,∃ Q≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (Inormal:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      let f:=P.list.f i
      let m:=ActualPhaseP18Data.nonoscMarker (P:=P) i t
      let dm:=S.nonoscGradient i t
      let ξ:=fun y=>m y/f y
      ∃ dξ:Amb (I k).dim→Amb (I k).dim,
        VolumeHOne ξ dξ∧(∀ᵐy∂round (I k).dim,|ξ y|≤N)∧
        (∀ᵐy∂round (I k).dim,m y=f y*ξ y)∧
        (∀ᵐy∂round (I k).dim,dm y-ξ y • gradS f y=f y • dξ y)∧
        (∀ᵐy∂round (I k).dim,P.sec10Psi i t y=0→ξ y=0∧dξ y=0)∧
        ∀{Y:Amb (I k).dim→ℝ},ContDiff ℝ ∞ Y→
          (∫ y,‖dξ y‖^2*Y y^2∂round (I k).dim)≤Q*(∫y,t⁻¹*Y y^2+‖gradS Y y‖^2∂round (I k).dim):=by
  obtain ⟨A,hA,C₁,hC₁,hHeat⟩:=selected_retained_nonoscillatory_heat L j hj c hc hK
  let D:=1-Real.exp (-1)
  have hD:0<D:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨N,Q,hN,hQ,hRatio⟩:=weak_phase_normalized_multiplier (b:=1/4) (M:=3) (B:=2)
    (C₀:=A/D) (C₁:=C₁/D) (by norm_num) (by norm_num) (div_nonneg hA hD.le) (div_nonneg hC₁ hD.le)
  refine ⟨N,hN,Q,hQ,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide Inormal δ C hδ S i hi t ht f m dm ξ
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hf:=P.list.f_smooth i
  have hm:=S.nonoscMarker_jet i hi ht
  have hmm:Measurable m:=by
    unfold m ActualPhaseP18Data.nonoscMarker
    exact (P.sec10Psi_measurable i t).add (((activationWeight_smooth K).continuous.measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i))).pow_const 2)
  have hB:=ActualPhaseP18Data.nonoscMarker_bounds (P:=P) hK i t
  have hψB:∀y,P.sec10Psi i t y∈Icc 0 1:=fun y=>activationEnlargement_between K (P.ctx i t y)
  have hmB:∀ᵐy∂round n,|m y|≤2:=Eventually.of_forall fun y=>by
    rw [abs_of_nonneg (hB y).1]
    exact (hB y).2.trans (by linarith only [(hψB y).2])
  have hZ:=volumeHOne_gradient_zero_on_value_zero hn hm hmm
  have hZψ:∀ᵐy∂round n,P.sec10Psi i t y=0→m y=0∧dm y=0:=by
    filter_upwards [hZ] with y hy hz
    have hz':m y=0:=le_antisymm ((hB y).2.trans_eq (by rw [hz,mul_zero])) (hB y).1
    exact ⟨hz',hy hz'⟩
  have hS:∀ᵐy∂round n,m y≠0∨dm y≠0→1/4<f y∧|f y|≤3:=by
    filter_upwards [hZψ] with y hy hd
    have hp:P.sec10Psi i t y≠0:=fun hz=>hd.elim (fun h=>h (hy hz).1) (fun h=>h (hy hz).2)
    have hh:=(activationEnlargement_support hK hp).1
    have he:f y=(P.ctx i t y) 0:=by
      change (amplitudeLevel i)⁻¹*r.a k y = r.a k y/amplitudeLevel i
      rw [div_eq_mul_inv,mul_comm]
    rw [he,abs_of_nonneg ((by norm_num : 0≤(1:ℝ)/2).trans hh.1.le)]
    exact ⟨(by norm_num: (1:ℝ)/4<1/2).trans hh.1,hh.2.le⟩
  have hH:=hHeat I r p Nmin hJ P Iwide Inormal S i hi ht
  have hGrad:Integrable (fun y=>‖gradS f y‖^2) (round n):=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).integrable_norm_pow (p:=2) (by norm_num)
  have hAmp:Integrable (fun y=>(m y)^2*‖gradS f y‖^2) (round n):=hGrad.bdd_mul
    (hmm.pow_const 2).aestronglyMeasurable (c:=4) (hmB.mono fun y hy=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq (by norm_num))
  have hM₀:∀{Y:Amb n→ℝ},ContDiff ℝ ∞ Y→(∫y,‖dm y‖^2*Y y^2∂round n)≤(A/D)*
      (∫y,t⁻¹*Y y^2+‖gradS Y y‖^2∂round n):=by
    intro Y hY
    exact round_positive_trace_integrable hn (hm.2.1.integrable_norm_pow (p:=2) (by norm_num))
      (Eventually.of_forall fun _=>sq_nonneg _) hY ht.1 hA ((round_support n).mono fun y hy=>(hH y hy).1)
  have hM₁:∀{Y:Amb n→ℝ},ContDiff ℝ ∞ Y→(∫y,(m y)^2*‖gradS f y‖^2*Y y^2∂round n)≤(C₁/D)*
      (∫y,t⁻¹*Y y^2+‖gradS Y y‖^2∂round n):=by
    intro Y hY
    exact round_positive_trace_integrable hn hAmp (Eventually.of_forall fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hY ht.1 hC₁ ((round_support n).mono fun y hy=>(hH y hy).2)
  obtain ⟨dξ,hξ,hξB,hVal,hGrad,hZero,hMul⟩:=hRatio hn hf hm hmB hS ht.1 hM₀ hM₁
  refine ⟨dξ,hξ,hξB,hVal,hGrad,?_,hMul⟩
  filter_upwards [hZψ,hZero] with y hy hz hψ
  have h:=hy hψ
  exact ⟨by dsimp [ξ];rw [h.1,zero_div],hz h⟩

end YauGap.Recovery
