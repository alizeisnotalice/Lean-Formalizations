module
public import Gap.Recovery.Section10.ActualPhaseP30ThetaFisher
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

def phaseMajorantGradientLaw (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
    (p:∀k,RoundDensityBounds (I k).ρ)(k:ℕ):Measure (Amb (I k).dim):=
  (weighted (I k).ρ).withDensity fun x=>
    ENNReal.ofReal ⟪(I k).A x (roundH2Gradient (recoverySelectedMajorant I r p k) x),
        roundH2Gradient (recoverySelectedMajorant I r p k) x⟫_ℝ

namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
set_option maxHeartbeats 1300000 in
theorem phaseThetaD_fisher_row {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1){ℓ A:ℝ}(hA:∀m,|deriv (phaseUpperCutoff ℓ) m|≤A)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    let ν:=phaseMajorantGradientLaw I r p k
    (∫⁻x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseThetaD φ ℓ i t) x)∂weighted (I k).ρ)≤
      ENNReal.ofReal (27*A^2)*(ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
        ∫⁻x, ENNReal.ofReal (S.F i (t,x))∂ν):=by
  intro ν
  let τ:=weighted (I k).ρ
  let g:Amb (I k).dim→Amb (I k).dim:=roundH2Gradient (recoverySelectedMajorant I r p k)
  let E x:=ENNReal.ofReal ⟪(I k).A x (g x),g x⟫_ℝ
  let f x:=ENNReal.ofReal (S.F i (t,x))
  have hg:Measurable g:=(Lp.stronglyMeasurable _).measurable
  have hAp:Continuous (fun z:End (I k).dim×Amb (I k).dim=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have hAg:Measurable (fun x=>(I k).A x (g x)):=hAp.measurable.comp ((I k).pair.2.1.continuous.measurable.prodMk hg)
  have hE:Measurable E:=(hAg.inner hg).ennreal_ofReal
  have hf:Measurable f:=(S.fields i hi).1.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
  have hSlice:(∫⁻x,E x*f x∂τ)=∫⁻x,f x∂ν:=by
    change (∫⁻ x,(E*f) x∂τ)=_
    exact (lintegral_withDensity_eq_lintegral_mul _ hE hf).symm
  refine (lintegral_mono_ae (g:=fun x=>ENNReal.ofReal (27*A^2)*(ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(E x*f x))) ?_).trans ?_
  · filter_upwards [S.phaseThetaD_fisher_bound hφ hA i hi t] with x hx
    refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
    have hF:0≤S.F i (t,x):=((S.fields i hi).2.2.2.2.1 (t,x)).1
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) (sq_nonneg _)) hF),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) (sq_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg A))]
    dsimp only [E,f,g];ac_rfl
  · have hm:Measurable (fun x=>E x*f x):=hE.mul hf
    have hm2:Measurable (fun x=>ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(E x*f x)):=measurable_const.mul hm
    rw [lintegral_const_mul (μ:=τ) (ENNReal.ofReal (27*A^2)) hm2,
      lintegral_const_mul (μ:=τ) (ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)) hm,hSlice]
end ActualPhaseSecondMarkerData
end YauGap.Recovery
