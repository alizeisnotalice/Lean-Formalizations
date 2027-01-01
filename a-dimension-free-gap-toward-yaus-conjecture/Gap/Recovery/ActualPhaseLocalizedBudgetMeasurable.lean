module
public import Gap.Recovery.ActualPhaseP28CostMeasurable
public import Gap.Recovery.ActualPhaseLocalizedIntrinsicComplete
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
theorem phase_smooth_deriv_contDiff {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (deriv f):=
  (show ContDiff ℝ ((∞:ℕ∞ω)+1) f by simpa using hf).deriv'
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem localizedXiD_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.localizedXiD φ ℓ i)):=by
  let n:=(I k).dim
  let X:=ℝ×Amb n
  let w: X→ℝ:=Function.uncurry (P.sec10w i)
  let F:=S.second.F i
  let dw:X→Amb n:=Function.uncurry (S.wJets.d i)
  let dF:=S.second.G i
  let m:X→ℝ:=localizedMajorValue (r:=r) (p:=p) (k:=k) i ∘ Prod.snd
  let dm:X→Amb n:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i ∘ Prod.snd
  let f:X→ℝ:=P.list.f i∘Prod.snd
  let df:X→Amb n:=gradS (P.list.f i)∘Prod.snd
  let χ:=risingCutoff (1/3) (2/3)
  have hχ:ContDiff ℝ ∞ χ:=risingCutoff_smooth _ _
  have hw:Measurable w:=(activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)
  have hF:Measurable F:=(S.second.fields i hi).1
  have hdw:Measurable dw:=S.wJets.hdm i hi
  have hdF:Measurable dF:=(S.second.fields i hi).2.1
  have hm:Measurable m:=((Lp.stronglyMeasurable _).measurable.const_smul _).comp measurable_snd
  have hdm:Measurable dm:=((Lp.stronglyMeasurable _).measurable.const_smul _).comp measurable_snd
  have hf:Measurable f:=(P.list.f_smooth i).continuous.measurable.comp measurable_snd
  have hdf:Measurable df:=(contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd
  let a:X×ℝ→ℝ:=fun z=>1-z.2
  let u:X×ℝ→ℝ:=fun z=>a z*w z.1+z.2*F z.1
  let du:X×ℝ→Amb n:=fun z=>a z • dw z.1+z.2 • dF z.1
  have ha:Measurable a:=measurable_const.sub measurable_snd
  have hu:Measurable u:=(ha.mul (hw.comp measurable_fst)).add (measurable_snd.mul (hF.comp measurable_fst))
  have hdu:Measurable du:=(ha.smul (hdw.comp measurable_fst)).add (measurable_snd.smul (hdF.comp measurable_fst))
  have hD:Measurable (fun z:X=>phaseDividedDifference χ (w z) (F z)):=
    (((phase_smooth_deriv_contDiff hχ).continuous.measurable.comp hu).stronglyMeasurable.integral_prod_right').measurable
  have hDD:Measurable (fun z:X=>phaseDividedGradient χ (w z) (F z) (dw z) (dF z)):=
    (((phase_smooth_deriv_contDiff (phase_smooth_deriv_contDiff hχ)).continuous.measurable.comp hu).smul hdu).stronglyMeasurable.integral_prod_right'.measurable
  have hv:=((phaseUpperCutoff_smooth ℓ).continuous.measurable.comp hm)
  have hvD:=((phase_smooth_deriv_contDiff (phaseUpperCutoff_smooth ℓ)).continuous.measurable.comp hm)
  have hP:=hφ.continuous.measurable.comp hf
  have hPD:=(phase_smooth_deriv_contDiff hφ).continuous.measurable.comp hf
  exact (((hP.mul hv).smul hDD).add (((hP.mul hD).mul hvD).smul hdm)).add (((hD.mul hv).mul hPD).smul hdf)

theorem localizedHD_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.localizedHD φ ℓ i)):=by
  let n:=(I k).dim
  let X:=ℝ×Amb n
  let F:=S.second.F i
  let dF:=S.second.G i
  let m:X→ℝ:=localizedMajorValue (r:=r) (p:=p) (k:=k) i ∘ Prod.snd
  let dm:X→Amb n:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i ∘ Prod.snd
  let f:X→ℝ:=P.list.f i∘Prod.snd
  let df:X→Amb n:=gradS (P.list.f i)∘Prod.snd
  have hF:Measurable F:=(S.second.fields i hi).1
  have hdF:Measurable dF:=(S.second.fields i hi).2.1
  have hm:Measurable m:=((Lp.stronglyMeasurable _).measurable.const_smul _).comp measurable_snd
  have hdm:Measurable dm:=((Lp.stronglyMeasurable _).measurable.const_smul _).comp measurable_snd
  have hf:Measurable f:=(P.list.f_smooth i).continuous.measurable.comp measurable_snd
  have hdf:Measurable df:=(contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd
  have hu:=((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp hF)
  have huD:=((phase_smooth_deriv_contDiff (risingCutoff_smooth (1/3) (2/3))).continuous.measurable.comp hF)
  have hv:=((phaseUpperCutoff_smooth ℓ).continuous.measurable.comp hm)
  have hvD:=((phase_smooth_deriv_contDiff (phaseUpperCutoff_smooth ℓ)).continuous.measurable.comp hm)
  have hP:=hφ.continuous.measurable.comp hf
  have hPD:=(phase_smooth_deriv_contDiff hφ).continuous.measurable.comp hf
  exact ((((hP.mul hv).mul huD).smul hdF).add (((hP.mul hu).mul hvD).smul hdm)).add (((hu.mul hv).mul hPD).smul hdf)

def phaseStressCost (g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(i:ℕ)(t:ℝ):ℝ:=
  ∫x,⟪(I k).A x (g i t x),g i t x⟫_ℝ∂weighted (I k).ρ

theorem phaseStressCost_measurable (g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(i:ℕ)
    (hg:Measurable (Function.uncurry (g i))):Measurable (phaseStressCost (I:=I) (k:=k) g i):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hAm:Measurable (fun q:ℝ×Amb n=>(I k).A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  exact (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk hg)).inner hg).stronglyMeasurable.integral_prod_right'.measurable

theorem phaseStressCost_ofReal (p₀:RoundDensityBounds (I k).ρ) (g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(i:ℕ)(t:ℝ)
    (hg:MemLp (g i t) 2 (round (I k).dim)):
    ENNReal.ofReal (phaseStressCost (I:=I) (k:=k) g i t)=
      ∫⁻x,ENNReal.ofReal ⟪(I k).A x (g i t x),g i t x⟫_ℝ∂weighted (I k).ρ:=
  ofReal_integral_eq_lintegral_ofReal (weak_stress_energy_integrable (I k).pair ((hg.smul_measure ENNReal.coe_lt_top.ne).mono_measure p₀.weighted_le))
    ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)

theorem phaseStressCost_nonneg (g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(i:ℕ)(t:ℝ):
    0≤phaseStressCost (I:=I) (k:=k) g i t:=integral_nonneg_of_ae
      ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
end ActualPhaseP18Data
end YauGap.Recovery
