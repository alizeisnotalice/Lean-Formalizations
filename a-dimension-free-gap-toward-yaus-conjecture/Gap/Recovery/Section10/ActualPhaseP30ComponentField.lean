module
public import Gap.Recovery.Section10.ActualPhaseP30PairingYoung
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
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
theorem phase_P30_component_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)
    (i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.phaseChiD φ ℓ i))∧
    Measurable (Function.uncurry (S.phaseThetaD φ ℓ i))∧
    Measurable (Function.uncurry (S.phaseRemovedD φ ℓ i)):=by
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i
  let dm:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i
  let F:=S.F i
  let G:=S.G i
  let χ:=risingCutoff (1/3) (2/3)
  let θ:=phaseUpperCutoff ℓ
  have hm:Measurable m:=measurable_const.smul (Lp.stronglyMeasurable _).measurable
  have hdm:Measurable dm:=measurable_const.smul (Lp.stronglyMeasurable _).measurable
  have hF:Measurable F:=(S.fields i hi).1
  have hG:Measurable G:=(S.fields i hi).2.1
  have hφ':Continuous (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hχ':Continuous (deriv χ):=(contDiff_infty_iff_deriv.mp (risingCutoff_smooth _ _)).2.continuous
  have hθ':Continuous (deriv θ):=(contDiff_infty_iff_deriv.mp (phaseUpperCutoff_smooth ℓ)).2.continuous
  have hφf:Measurable (fun z:ℝ×Amb (I k).dim=>φ (P.list.f i z.2)):=
    hφ.continuous.measurable.comp ((P.list.f_smooth i).continuous.measurable.comp measurable_snd)
  have hφdf:Measurable (fun z:ℝ×Amb (I k).dim=>deriv φ (P.list.f i z.2)):=
    hφ'.measurable.comp ((P.list.f_smooth i).continuous.measurable.comp measurable_snd)
  have hχF:Measurable (χ∘F):=(risingCutoff_smooth _ _).continuous.measurable.comp hF
  have hχdF:Measurable (deriv χ∘F):=hχ'.measurable.comp hF
  have hθm:Measurable (fun z:ℝ×Amb (I k).dim=>θ (m z.2)):=(phaseUpperCutoff_smooth ℓ).continuous.measurable.comp (hm.comp measurable_snd)
  have hθdm:Measurable (fun z:ℝ×Amb (I k).dim=>deriv θ (m z.2)):=hθ'.measurable.comp (hm.comp measurable_snd)
  exact ⟨((hφf.mul (measurable_const.sub hθm)).mul hχdF).smul hG,
    ((hφf.mul hχF).mul hθdm).smul (hdm.comp measurable_snd),
    (((measurable_const.sub hθm).mul hχF).mul hφdf).smul ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd)⟩

theorem phase_P30_component_zero {φ:ℝ→ℝ}(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim)
    (hV:S.enlargedValue i t x=0):
    S.phaseChiD φ ℓ i t x=0∧S.phaseThetaD φ ℓ i t x=0∧S.phaseRemovedD φ ℓ i t x=0:=by
  have hF:S.F i (t,x)=0:=by
    unfold enlargedValue at hV
    rw [←P.phasePsiRoot_sq] at hV
    nlinarith [sq_nonneg (P.phasePsiRoot i t x),sq_nonneg (S.F i (t,x))]
  have hχ:risingCutoff (1/3) (2/3) 0=0:=risingCutoff_zero (by norm_num) (by norm_num)
  have hConst:risingCutoff (1/3) (2/3)=ᶠ[𝓝 (0:ℝ)] fun _=>(0:ℝ):=
    (show ∀ᶠ x in 𝓝 (0:ℝ),x∈Iio (1/3) from Iio_mem_nhds (by norm_num)).mono fun y hy=>risingCutoff_zero (by norm_num) hy.le
  have hχd:deriv (risingCutoff (1/3) (2/3)) 0=0:=by rw [hConst.deriv_eq,deriv_const]
  simp only [phaseChiD,phaseThetaD,phaseRemovedD,hF,hχ,hχd,mul_zero,zero_mul,zero_smul,and_self]
end ActualPhaseSecondMarkerData
end YauGap.Recovery
