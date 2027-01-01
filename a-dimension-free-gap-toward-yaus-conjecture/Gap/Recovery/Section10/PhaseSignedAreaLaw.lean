module
public import Gap.Recovery.Section10.ActualPhaseMovementLaw
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

theorem sec10RowAreaLaw_integral (indices:Finset ℕ)(weight:ℕ→ℝ≥0∞)(T:ℝ)
    {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {F:ℕ×(ℝ×X)→ℝ}(hF:Measurable F)
    (hInt:Integrable F (sec10RowAreaLaw indices weight T μ))
    (hW:∀i∈indices,weight i≠(∞:ℝ≥0∞)):
    (∫ x,F x∂sec10RowAreaLaw indices weight T μ)=
      ∑i∈indices,(weight i).toReal*(∫t,∫y,F (i,t,y)∂μ∂logTime T):=by
  classical
  unfold sec10RowAreaLaw at hInt ⊢
  have hi:=integrable_finsetSum_measure.mp hInt
  rw [integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_smul_measure,smul_eq_mul]
  by_cases hz:weight i=0
  · simp [hz]
  have hm:Measurable (fun p:ℝ×X=>(i,p)):=measurable_const.prodMk measurable_id
  have hM := (integrable_smul_measure hz (hW i hi')).mp (hi i hi')
  have hP := (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mp hM
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  congr 1
  exact integral_prod _ hP

end YauGap.Recovery
