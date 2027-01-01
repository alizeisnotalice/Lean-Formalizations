module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryRatio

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

def nonoscRatio (i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=nonoscMarker (P:=P) i t x/P.list.f i x

def nonoscD₀ (i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  S.nonoscGradient i t x- nonoscRatio (P:=P) i t x • gradS (P.list.f i) x

def nonoscRatioGradient (i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (P.list.f i x)⁻¹ • S.nonoscD₀ i t x

theorem nonoscRatio_measurable (i:ℕ):Measurable (Function.uncurry (nonoscRatio (P:=P) i)):=by
  unfold nonoscRatio nonoscMarker Function.uncurry
  exact (((activationEnlargement_smooth K).continuous.measurable.comp (P.ctx_measurable i)).add
    (((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)).pow_const 2)).div
      ((P.list.f_smooth i).continuous.measurable.comp measurable_snd)

theorem nonoscGradient_measurable (i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (S.nonoscGradient i)):=by
  have hw:Measurable (fun q:ℝ×Amb (I k).dim=>P.sec10w i q.1 q.2):=
    (activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)
  exact (S.ψJets.hdm i hi).add ((hw.smul (S.wJets.hdm i hi)).add (hw.smul (S.wJets.hdm i hi)))

theorem nonoscD₀_measurable (i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (S.nonoscD₀ i)):=
  (S.nonoscGradient_measurable i hi).sub ((nonoscRatio_measurable (P:=P) i).smul
    ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd))

theorem nonoscRatioGradient_measurable (i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (S.nonoscRatioGradient i)):=
  (((P.list.f_smooth i).continuous.measurable.comp measurable_snd).inv).smul (S.nonoscD₀_measurable i hi)

/-- The quotient returned by the weak multiplier coincides with the
literal jointly measurable formula, including the exact zero region.
No measurable selection over regularizers or time is needed. -/
theorem nonoscRatioGradient_eq_of_weak (hK:0<K)(i:ℕ)(t:ℝ)
    {d:Amb (I k).dim→Amb (I k).dim}
    (hGrad:∀ᵐy∂round (I k).dim,S.nonoscD₀ i t y=P.list.f i y • d y)
    (hZero:∀ᵐy∂round (I k).dim,P.sec10Psi i t y=0→d y=0):
    S.nonoscRatioGradient i t=ᵐ[round (I k).dim] d:=by
  filter_upwards [hGrad,hZero] with y hg hz
  unfold nonoscRatioGradient
  rw [hg,smul_smul]
  by_cases hf:P.list.f i y=0
  · have hψ:P.sec10Psi i t y=0:=by
      by_contra hn
      have hh:=(activationEnlargement_support hK hn).1
      have he:P.list.f i y=(P.ctx i t y) 0:=by
        change (amplitudeLevel i)⁻¹*r.a k y=r.a k y/amplitudeLevel i
        rw [div_eq_mul_inv,mul_comm]
      rw [←he,hf] at hh
      linarith only [hh.1]
    rw [hz hψ,smul_zero]
  · rw [inv_mul_cancel₀ hf,one_smul]

end ActualPhaseP18Data
end YauGap.Recovery
