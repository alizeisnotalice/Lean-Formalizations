module
public import Gap.Recovery.Section10.ActualPhaseP30Complete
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
def phaseP32ChiD (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (S.F i (t,x))) • S.G i (t,x)
def phaseP32LeadingD (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (risingCutoff (1/3) (2/3) (S.F i (t,x))*deriv φ (P.list.f i x)) • gradS (P.list.f i) x

theorem phaseP32_split {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    S.displacementMarkerGradient φ i t x=S.phaseP32ChiD φ i t x+S.phaseP32LeadingD φ i t x:=by
  unfold displacementMarkerGradient phaseP32ChiD phaseP32LeadingD
  rw [round_gradient_chain ((P.list.f_smooth i).differentiable (by simp)) (hφ.differentiable (by simp)),smul_smul,smul_smul]

theorem phaseP32_fields_borel {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.phaseP32ChiD φ i))∧
    Measurable (Function.uncurry (S.phaseP32LeadingD φ i)):=by
  have hF:Measurable (S.F i):=(S.fields i hi).1
  have hG:Measurable (S.G i):=(S.fields i hi).2.1
  have hχ:ContDiff ℝ ∞ (risingCutoff (1/3) (2/3)):=risingCutoff_smooth _ _
  have hχ':Continuous (deriv (risingCutoff (1/3) (2/3))):=(contDiff_infty_iff_deriv.mp hχ).2.continuous
  have hφ':Continuous (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hφf:Measurable (fun z:ℝ×Amb (I k).dim=>φ (P.list.f i z.2)) :=hφ.continuous.measurable.comp ((P.list.f_smooth i).continuous.measurable.comp (measurable_snd (α:=ℝ)))
  have hφdf:Measurable (fun z:ℝ×Amb (I k).dim=>deriv φ (P.list.f i z.2)) :=hφ'.measurable.comp ((P.list.f_smooth i).continuous.measurable.comp (measurable_snd (α:=ℝ)))
  exact ⟨(hφf.mul (hχ'.measurable.comp hF)).smul hG,
    ((hχ.continuous.measurable.comp hF).mul hφdf).smul ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd)⟩

theorem phaseP32_chi_support (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    S.phaseP32ChiD φ i t x≠0→(1/9:ℝ)≤S.enlargedValue i t x:=by
  intro hn
  have hF:1/3≤S.F i (t,x):=by
    by_contra h
    have hsmall:=lt_of_not_ge h
    have hConst:risingCutoff (1/3) (2/3)=ᶠ[𝓝 (S.F i (t,x))] fun _=>(0:ℝ):=
      (show ∀ᶠ y in 𝓝 (S.F i (t,x)),y∈Iio (1/3) from Iio_mem_nhds hsmall).mono
        fun y hy=>risingCutoff_zero (by norm_num) hy.le
    have he:deriv (risingCutoff (1/3) (2/3)) (S.F i (t,x))=0:=by rw [hConst.deriv_eq,deriv_const]
    exact hn (by unfold phaseP32ChiD;rw [he,mul_zero,zero_smul])
  unfold enlargedValue
  rw [←P.phasePsiRoot_sq]
  nlinarith only [sq_nonneg (S.F i (t,x)-1/3),sq_nonneg (P.phasePsiRoot i t x),hF]

theorem phaseP32_leading_support (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    S.phaseP32LeadingD φ i t x≠0→(1/9:ℝ)≤S.enlargedValue i t x:=by
  intro hn
  have hF:1/3<S.F i (t,x):=by
    by_contra h
    have hz:risingCutoff (1/3) (2/3) (S.F i (t,x))=0:=risingCutoff_zero (by norm_num) (le_of_not_gt h)
    exact hn (by unfold phaseP32LeadingD;rw [hz,zero_mul,zero_smul])
  unfold enlargedValue
  rw [←P.phasePsiRoot_sq]
  nlinarith only [sq_nonneg (S.F i (t,x)-1/3),sq_nonneg (P.phasePsiRoot i t x),hF]
end ActualPhaseSecondMarkerData
end YauGap.Recovery
