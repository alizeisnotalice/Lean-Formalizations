module
public import R532.ActualRWStripCells

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

theorem rwWeightedFine_integrable_strip {δ:ℝ}(hδ:0<δ)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    Integrable (fun q=>rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwPointField_integrable_strip hδ P w hP).norm.const_mul (T.card:ℝ)).mono'
    ((rwFineTubeSum_continuous T δ).measurable.mul (rwPointField_measurable P w δ)).aestronglyMeasurable
  apply ae_of_all
  intro q
  change ‖rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (rwFineTubeSum_nonneg T δ q.1 q.2)]
  exact mul_le_mul_of_nonneg_right (rwFineTubeSum_le T δ q.1 q.2) (norm_nonneg _)

theorem rwWeightedLow_integrable_strip {δ S:ℝ}(hδ:0<δ)(hS:0<S)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    Integrable (fun q=>rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwPointField_integrable_strip hδ P w hP).norm.const_mul (rwBumpMassRatio/S*T.card)).mono'
    ((rwLowTubeSum_continuous T δ S).measurable.mul (rwPointField_measurable P w δ)).aestronglyMeasurable
  apply ae_of_all
  intro q
  change ‖rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (rwLowTubeSum_nonneg T δ S q.1 q.2 hS)]
  exact mul_le_mul_of_nonneg_right (rwLowTubeSum_le T δ S q.1 q.2 hS) (norm_nonneg _)

theorem rwWeightedHigh_integrable_strip {δ S:ℝ}(hδ:0<δ)(hS:0<S)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    Integrable (fun q=>rwHighTubeSum T δ S q*rwPointField P w δ q) rwGridMeasure:=by
  apply ((rwWeightedFine_integrable_strip hδ P T w hP).sub (rwWeightedLow_integrable_strip hδ hS P T w hP)).congr
  apply ae_of_all
  intro q
  change rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q-rwLowTubeSum T δ S q.1 q.2*rwPointField P w δ q=rwHighTubeSum T δ S q*rwPointField P w δ q
  unfold rwHighTubeSum
  ring


end
end R532
