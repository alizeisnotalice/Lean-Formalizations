module

public import Gap.Angular.MarkovPartition
public import Gap.Angular.MaskLipschitz

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

open Selection

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ι}

omit [Fintype ι] in
theorem partitionIndicatorLp_nonnegative (hf : Measurable f) (i : ι) :
    ∀ᵐ x ∂μ, 0 ≤ partitionIndicatorLp (μ := μ) hf i x := by
  filter_upwards [partitionIndicatorLp_ae (μ := μ) hf i] with x hx
  rw [hx]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem partitionTable_nonnegative (hf : Measurable f)
    (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hP : ∀ q : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ q x) → ∀ᵐ x ∂μ, 0 ≤ P q x)
    (i j : ι) :
    0 ≤ ⟪partitionIndicatorLp (μ := μ) hf i, P (partitionIndicatorLp (μ := μ) hf j)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [partitionIndicatorLp_nonnegative (μ := μ) hf i,hP _ (partitionIndicatorLp_nonnegative (μ := μ) hf j)] with x hi hj
  change 0 ≤ P (partitionIndicatorLp (μ := μ) hf j) x * partitionIndicatorLp (μ := μ) hf i x
  exact mul_nonneg hj hi

theorem partitionTable_rows (hf : Measurable f)
    (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hP : P (lpOne μ) = lpOne μ) (i : ι) :
    (∑ j, ⟪partitionIndicatorLp (μ := μ) hf i, P (partitionIndicatorLp (μ := μ) hf j)⟫_ℝ) =
      μ.real (f ⁻¹' {i}) := by
  rw [← inner_sum,← map_sum,partitionIndicator_total,hP,L2.inner_def]
  have he : (fun x ↦ ⟪partitionIndicatorLp (μ := μ) hf i x,lpOne μ x⟫_ℝ) =ᵐ[μ]
      (f ⁻¹' ({i} : Set ι)).indicator (fun _ : X ↦ (1 : ℝ)) := by
    filter_upwards [partitionIndicatorLp_ae (μ := μ) hf i,lpOne_ae μ] with x hx hy
    rw [hx,hy]
    simp
  rw [integral_congr_ae he,integral_indicator (hf (measurableSet_singleton i)),integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]

theorem lp_amplitude_mask_partition_pair_error
    (hf : Measurable f) (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hPos : ∀ q : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ q x) → ∀ᵐ x ∂μ, 0 ≤ P q x)
    (hSym : P.IsSymmetric) (hOne : P (lpOne μ) = lpOne μ)
    (a : ι → ℝ) {χ : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) :
    let z l := partitionArrayLp (μ := μ) hf (amplitudeMask χ j l ∘ a)
    let aS := partitionArrayLp (μ := μ) hf (amplitudeMaskAggregate χ j S ∘ a)
    |(∑ l ∈ S, ⟪z l,P (z l)⟫_ℝ) - ⟪aS,P (partitionArrayLp (μ := μ) hf a)⟫_ℝ| ≤
      (80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ‖partitionArrayLp (μ := μ) hf a‖^2 := by
  let K i j := ⟪partitionIndicatorLp (μ := μ) hf i,P (partitionIndicatorLp (μ := μ) hf j)⟫_ℝ
  have hS (i j : ι) : K i j = K j i :=
    (hSym (partitionIndicatorLp (μ := μ) hf i) (partitionIndicatorLp (μ := μ) hf j)).symm.trans (real_inner_comm _ _)
  have hN (i j : ι) : 0 ≤ K i j := partitionTable_nonnegative hf P hPos i j
  have hR (i : ι) : (∑ j, K i j) = μ.real (f ⁻¹' {i}) := partitionTable_rows hf P hOne i
  have hTable (u v : ι → ℝ) :
      ⟪partitionArrayLp (μ := μ) hf u,P (partitionArrayLp (μ := μ) hf v)⟫_ℝ = markovTablePair K u v :=
    partitionTable_pairing hf P u v
  dsimp only
  simp only [hTable,partitionArrayLp_normSq, ← hR]
  exact dyadicMarkovTable_pair_error K hN hS a hL hsupp hj S

end YauGap
