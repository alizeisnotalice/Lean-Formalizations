module
public import Gap.Recovery.Section10.PhaseThreeProfileExterior
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)


abbrev χ32:=risingCutoff (1/3) (2/3)

def coefficientForm (S:ActualPhaseP18Data P δ C hδ) (ℓ:ℕ)(Φ ζ:ℝ→ℝ)
    (z:PhaseProduct (I k).dim):Amb (I k).dim:=
  phaseCoefficientValue P ℓ Φ ζ z • Y.base S z

def coefficientDerivative (S:ActualPhaseP18Data P δ C hδ) (ℓ:ℕ)(Φ ζ:ℝ→ℝ)
    (z:PhaseProduct (I k).dim):TensorCoordinates (I k).dim:=
  amplitudeLevel z.2.1 • wedgeComponents
    (phaseCoefficientValue P ℓ Φ ζ z • (deriv χ32 (phaseProductValue S z) • phaseProductGradient S z)+
      χ32 (phaseProductValue S z) • phaseCoefficientGradient P ℓ Φ ζ z)
    (Y.grad z.2.1 (z.2.2,z.1))

private theorem measurable_weighted_wedge32 {m : ℕ} {X : Type*} [MeasurableSpace X]
    {a : X→ℝ} {g b : X→Amb m} (ha : Measurable a) (hg : Measurable g) (hb : Measurable b) :
    Measurable (fun z=>a z • wedgeComponents (g z) (b z)) := by
  let W : ℝ×(Amb m×Amb m)→TensorCoordinates m := fun p=>p.1 • wedgeComponents p.2.1 p.2.2
  have hW : Continuous W := continuous_fst.smul (continuous_wedgeComponents.comp continuous_snd)
  exact hW.measurable.comp (ha.prodMk (hg.prodMk hb))

set_option maxHeartbeats 1200000 in
theorem coefficientFields_measurable (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)
    {Φ ζ:ℝ→ℝ}(hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ):
    Measurable (Y.coefficientForm S ℓ Φ ζ)∧Measurable (Y.coefficientDerivative S ℓ Φ ζ):=by
  have hχ:ContDiff ℝ ∞ χ32:=risingCutoff_smooth _ _
  have hχd:Continuous (deriv χ32):=(contDiff_infty_iff_deriv.mp hχ).2.continuous
  have hC:=phaseCoefficientValue_measurable P ℓ hΦ.continuous hζ.continuous
  have hD:=phaseCoefficientGradient_measurable P ℓ hΦ hζ
  refine ⟨hC.smul (Y.base_measurable S),?_⟩
  let n:=(I k).dim
  let M:PhaseProduct n→ℝ:=fun z=>amplitudeLevel z.2.1
  let X:PhaseProduct n→Amb n:=fun z=>
    phaseCoefficientValue P ℓ Φ ζ z • (deriv χ32 (phaseProductValue S z) • phaseProductGradient S z)+
      χ32 (phaseProductValue S z) • phaseCoefficientGradient P ℓ Φ ζ z
  let G:PhaseProduct n→Amb n:=fun z=>Y.grad z.2.1 (z.2.2,z.1)
  have hm:Measurable M:=(measurable_of_countable amplitudeLevel).comp measurable_snd.fst
  have hX:Measurable X:=(hC.smul ((hχd.measurable.comp (phaseProductValue_measurable S)).smul
      (phaseProductGradient_measurable S))).add ((hχ.continuous.measurable.comp (phaseProductValue_measurable S)).smul hD)
  have hG:Measurable G:=phaseProduct_of_rows_measurable Y.grad Y.grad_measurable
  exact measurable_weighted_wedge32 hm hX hG
theorem coefficientFields_support (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(Φ ζ:ℝ→ℝ)
    (z:PhaseProduct (I k).dim)(hz:z∉supportSet S):
    Y.coefficientForm S ℓ Φ ζ z=0∧Y.coefficientDerivative S ℓ Φ ζ z=0:=by
  have hχ:ContDiff ℝ ∞ χ32:=risingCutoff_smooth _ _
  have hv:phaseProductValue S z≤1/4:=le_of_not_gt hz
  have h0:χ32 (phaseProductValue S z)=0:=risingCutoff_zero (by norm_num) (hv.trans (by norm_num))
  have h1:=nonnegative_cutoff_deriv_zero (fun v=>risingCutoff_nonneg (1/3) (2/3) v) h0
  refine ⟨by unfold coefficientForm;rw [Y.base_support S z hz,smul_zero],?_⟩
  unfold coefficientDerivative
  rw [h0,h1,zero_smul,smul_zero,zero_add,zero_smul]
  unfold wedgeComponents
  rw [map_zero]
  have he:(0:Amb (I k).dim →L[ℝ] ℝ).smulRight (Y.grad z.2.1 (z.2.2,z.1))=0:=by ext1 x; simp
  rw [he,map_zero,smul_zero]
end ActualPhaseP32BaseData
end YauGap.Recovery
