module

public import Gap.Geometry.LocalHeatMeasurability
public import Gap.Geometry.ActualLocalTensorM18
public import Gap.Core.RankOne.CovMeasure

/-! # Joint Borel regularity of actual two- and three-tensor jets -/

@[expose] public noncomputable section

open MeasureTheory YauGap.Selection
open scoped ContDiff
namespace YauGap.Geometry

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

theorem tensor_lie_measurable {U : X → Amb n → End n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) (K : End n) :
    Measurable (fun q : X × Amb n => tensorLieDerivative K (U q.1) q.2) := by
  have hD := measurable_parameter_derivative hU measurable_fst measurable_snd
    (K.continuous.measurable.comp measurable_snd) (fun q => (hd q.1).differentiable (by simp) q.2)
  exact (hD.add (hU.mul_const K)).sub (hU.const_mul K)

theorem rankThree_lie_measurable {U : X → Amb n → RankThree n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) (K : End n) :
    Measurable (fun q : X × Amb n => rankThreeLieDerivative K (U q.1) q.2) := by
  have hD := measurable_parameter_derivative hU measurable_fst measurable_snd
    (K.continuous.measurable.comp measurable_snd) (fun q => (hd q.1).differentiable (by simp) q.2)
  exact hD.add ((rankThreeSlotCLM K).continuous.measurable.comp hU)

theorem tensor_jet_measurable {U : X → Amb n → End n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => rotationTensorJet (U q.1) q.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => TensorCoordinates n)).symm.continuous.measurable.comp
  refine Measurable.of_eval fun i => (measurable_const (a := Real.sqrt (1/(2*(n : ℝ))))).smul ?_
  exact tensorCoordinates.toContinuousLinearMap.continuous.measurable.comp
    (tensor_lie_measurable hU hd (coordinateKilling i))

theorem rankThree_jet_measurable {U : X → Amb n → RankThree n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => rankThreeJet (U q.1) q.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => RankThree n)).symm.continuous.measurable.comp
  exact Measurable.of_eval fun i => (measurable_const (a := Real.sqrt (1/(2*(n : ℝ))))).smul
    (rankThree_lie_measurable hU hd (coordinateKilling i))

theorem tensor_full_jet_measurable {U : X → Amb n → End n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => tensorScaledCutJet 1 (fun _ => 1) (U q.1) q.2) := by
  apply (WithLp.prod_continuous_toLp 2 (TensorCoordinates n) (TensorLieJet n)).measurable.comp
  exact ((measurable_const (a := Real.sqrt (1:ℝ)⁻¹*1)).smul
    (tensorCoordinates.toContinuousLinearMap.continuous.measurable.comp hU)).prodMk
    ((measurable_const (a := (1:ℝ))).smul (tensor_jet_measurable hU hd))

theorem rankThree_full_jet_measurable {U : X → Amb n → RankThree n} (hU : Measurable (Function.uncurry U))
    (hd : ∀ r, ContDiff ℝ ∞ (U r)) :
    Measurable (fun q : X × Amb n => rankThreeFullJet (U q.1) q.2) := by
  apply (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).measurable.comp
  exact ((measurable_const (a := Real.sqrt (1:ℝ)⁻¹*1)).smul hU).prodMk
    ((measurable_const (a := (1:ℝ))).smul (rankThree_jet_measurable hU hd))

end YauGap.Geometry
