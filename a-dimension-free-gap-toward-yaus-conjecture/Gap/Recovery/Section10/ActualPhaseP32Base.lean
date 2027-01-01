module
public import Gap.Recovery.Section10.ActualPhaseP32ChiField
public import Gap.Recovery.ActualPhaseDefectFields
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
structure ActualPhaseP32BaseData (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ) where
  grad:ℕ→ℝ×Amb (I k).dim→Amb (I k).dim
  grad_measurable:∀i,Measurable (grad i)
  grad_ae:∀i t,0≤h*t→(fun x=>grad i (t,x))=ᵐ[round (I k).dim] roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)

theorem exists_actual_phaseP32_base_data {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ):
    Nonempty (ActualPhaseP32BaseData P hφ hφB h):=by
  choose G H hG hH hGe hHe using fun i=>phaseScaledGraph_borel_jets (P:=P) hφ hφB h i
  exact ⟨⟨fun i z=>G i z.1 z.2,hG,hGe⟩⟩
namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)
def base (S:ActualPhaseP18Data P δ C hδ)(z:PhaseProduct (I k).dim):Amb (I k).dim:=
  (amplitudeLevel z.2.1*risingCutoff (1/3) (2/3) (phaseProductValue S z)) • Y.grad z.2.1 (z.2.2,z.1)
def supportSet (S:ActualPhaseP18Data P δ C hδ):Set (PhaseProduct (I k).dim):=
  {z | (1/4:ℝ)<phaseProductValue S z}

theorem base_measurable (S:ActualPhaseP18Data P δ C hδ):Measurable (Y.base S):=
  (((measurable_of_countable amplitudeLevel).comp measurable_snd.fst).mul
    ((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp (phaseProductValue_measurable S))).smul
    (phaseProduct_of_rows_measurable Y.grad Y.grad_measurable)
theorem supportSet_measurable (S:ActualPhaseP18Data P δ C hδ):MeasurableSet (supportSet S):=
  measurableSet_lt measurable_const (phaseProductValue_measurable S)
theorem base_support (S:ActualPhaseP18Data P δ C hδ)(z:PhaseProduct (I k).dim):
    z∉supportSet S→Y.base S z=0:=by
  intro hz
  have h:phaseProductValue S z≤1/4:=le_of_not_gt hz
  unfold base
  rw [risingCutoff_zero (by norm_num) (h.trans (by norm_num)),mul_zero,zero_smul]
theorem supportSet_overlap (S:ActualPhaseP18Data P δ C hδ):
    ∀ᵐ x∂round (I k).dim,dyadicLogTime P.indices T {t | (x,t)∈supportSet S}≤
      ENNReal.ofReal (4*phaseExteriorOverlapBound):=by
  have h:=phaseProduct_threshold_overlap S (by norm_num:(0:ℝ)<1/4)
  have he : phaseExteriorOverlapBound / (1/4:ℝ) = 4*phaseExteriorOverlapBound := by ring
  rw [he] at h
  exact h
end ActualPhaseP32BaseData
end YauGap.Recovery
