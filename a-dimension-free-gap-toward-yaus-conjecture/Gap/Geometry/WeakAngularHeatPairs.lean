module

public import Gap.Geometry.WeakAngularRotationActions
public import Gap.Geometry.WeakRotationPairHeat
public import Gap.Geometry.WeakAngularSourceRepresentatives

/-! # Four physical heat pairings acting on volume L² representatives -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def angularScalarPair (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) →L[ℝ] ℝ :=
  weakRotationVolumePair angularScalarAction angularScalarAction_continuous.measurable angularScalarAction_isometry μ

def angularVectorPair (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Lp (Amb n) 2 (round n) →L[ℝ] Lp (Amb n) 2 (round n) →L[ℝ] ℝ :=
  weakRotationVolumePair angularVectorAction angularVectorAction_continuous.measurable angularVectorAction_isometry μ

def angularTensorPair (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp (TensorCoordinates n) 2 (round n) →L[ℝ] ℝ :=
  weakRotationVolumePair angularTensorAction angularTensorAction_continuous.measurable angularTensorAction_isometry μ

def angularRankThreePair (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Lp (RankThree n) 2 (round n) →L[ℝ] Lp (RankThree n) 2 (round n) →L[ℝ] ℝ :=
  weakRotationVolumePair angularRankThreeAction angularRankThreeAction_continuous.measurable angularRankThreeAction_isometry μ

theorem angularScalarPair_heat (hn : 0 < n) (t : NNReal) {u v : Amb n → ℝ}
    (hu : Continuous u) (hv : Continuous v) {U V : Lp ℝ 2 (round n)}
    (hU : U =ᵐ[round n] u) (hV : V =ᵐ[round n] v) :
    angularScalarPair (tensorHeatLaw n hn t) U V =
      ∫ x,u x*scalarRotationHeat hn t v x ∂round n := by
  unfold angularScalarPair
  rw [weakRotationVolumePair_continuous_expand _ angularScalarAction_continuous _ _ hu hv hU hV]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪u x,scalarRotationHeat hn t v x⟫_ℝ = _
    rw [Real.inner_apply]

theorem angularVectorPair_heat (hn : 0 < n) (t : NNReal) {u v : Amb n → Amb n}
    (hu : Continuous u) (hv : Continuous v) {U V : Lp (Amb n) 2 (round n)}
    (hU : U =ᵐ[round n] u) (hV : V =ᵐ[round n] v) :
    angularVectorPair (tensorHeatLaw n hn t) U V = roundVectorPair n u (vectorRotationHeat hn t v) := by
  unfold angularVectorPair
  exact weakRotationVolumePair_continuous_expand _ angularVectorAction_continuous _ _ hu hv hU hV

theorem angularRankThreePair_heat (hn : 0 < n) (t : NNReal) {u v : Amb n → RankThree n}
    (hu : Continuous u) (hv : Continuous v) {U V : Lp (RankThree n) 2 (round n)}
    (hU : U =ᵐ[round n] u) (hV : V =ᵐ[round n] v) :
    angularRankThreePair (tensorHeatLaw n hn t) U V =
      ∫ x,⟪u x,rankThreeRotationHeat hn t v x⟫_ℝ ∂round n := by
  unfold angularRankThreePair
  exact weakRotationVolumePair_continuous_expand _ angularRankThreeAction_continuous _ _ hu hv hU hV

theorem angularTensorPair_heat (hn : 0 < n) (t : NNReal) {u v : Amb n → End n}
    (hu : Continuous u) (hv : Continuous v) {U V : Lp (TensorCoordinates n) 2 (round n)}
    (hU : U =ᵐ[round n] fun x => tensorCoordinates (u x)) (hV : V =ᵐ[round n] fun x => tensorCoordinates (v x)) :
    angularTensorPair (tensorHeatLaw n hn t) U V = roundTensorPair n u (tensorRotationHeat hn t v) := by
  unfold angularTensorPair
  rw [weakRotationVolumePair_continuous_expand _ angularTensorAction_continuous _ _
    ((tensorCoordinatesCLM n).continuous.comp hu) ((tensorCoordinatesCLM n).continuous.comp hv) hU hV]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change ⟪tensorCoordinates (u x),∫ g,angularTensorAction g (tensorCoordinates (v ((g : End n) x)))
    ∂tensorHeatLaw n hn t⟫_ℝ = _
  simp_rw [angularTensorAction_apply]
  change ⟪tensorCoordinates (u x),∫ g,tensorCoordinatesCLM n (rotateTensor g v x) ∂tensorHeatLaw n hn t⟫_ℝ =
    ⟪tensorCoordinates (u x),tensorCoordinatesCLM n (tensorRotationHeat hn t v x)⟫_ℝ
  rw [(tensorCoordinatesCLM n).integral_comp_comm (rotateTensor_integrable hn t hv x)]
  rfl

end YauGap.Geometry
