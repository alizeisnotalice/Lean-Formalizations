module
public import R564R566.DivergentPreservation
public import R564R566.ErgodicCorner
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology MeasureTheory Finset
namespace PTZ.R564R566

def actualCornerAverage (r:ℕ → ℕ) (η:ProbabilityMeasure EventSymbolSpace) (N:ℕ) : ℝ :=
  (∑ i∈range N,(η:Measure EventSymbolSpace).real (cornerEvent (r i:ℤ)))/(N:ℝ)

theorem actualCornerAverage_eq (r:ℕ → ℕ) (η:ProbabilityMeasure EventSymbolSpace) :
    actualCornerAverage r η=avgProbe (fun i=>cornerTestBCF (r i:ℤ)) η := by
  funext N
  unfold actualCornerAverage avgProbe
  congr 1
  apply sum_congr rfl
  intro i hi
  exact (cornerTest_integral_eq_measure η (r i:ℤ)).symm

theorem exists_ergodic_divergent_corner (ν:ProbabilityMeasure EventSymbolSpace)
    (hInv:∀ h,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν)
    (r:ℕ → ℕ) (hDiv:¬∃ L:ℝ,Tendsto (actualCornerAverage r ν) atTop (𝓝 L)) :
    ∃ η:ProbabilityMeasure EventSymbolSpace,(∀ h,MeasurePreserving (planeShift h) (η:Measure EventSymbolSpace) η) ∧
      JointErgodic η ∧ ¬∃ L:ℝ,Tendsto (actualCornerAverage r η) atTop (𝓝 L) := by
  simp_rw [actualCornerAverage_eq] at hDiv ⊢
  refine exists_ergodic_divergent_probe (planeShift (K:=Bool)) planeShift_continuous planeShift_zero
    planeShift_add ν hInv (fun i=>cornerTestBCF (r i:ℤ)) ?_ hDiv
  intro i x
  change 0≤cornerTest (r i:ℤ) x ∧ cornerTest (r i:ℤ) x≤1
  rw [cornerTest_indicator]
  by_cases hx:x∈cornerEvent (r i:ℤ) <;> simp [eventIndicator,hx]

end PTZ.R564R566
