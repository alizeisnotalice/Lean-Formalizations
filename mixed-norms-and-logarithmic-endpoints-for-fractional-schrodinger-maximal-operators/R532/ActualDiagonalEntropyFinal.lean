module
public import R532.ActualDiagonalEntropyDyadic
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

theorem diagonalDyadicChildren_parent_mem (K m k:ℕ){j:ℤ}(hj:j∈diagonalDyadicIndices K (m+k)):
    j/(2:ℤ)^k∈diagonalDyadicIndices K m:=by
  have H:=Finset.mem_Icc.mp hj
  have hD:0<(2:ℤ)^k:=by positivity
  apply Finset.mem_Icc.mpr
  constructor
  · apply (Int.le_ediv_iff_mul_le hD).mpr
    rw[show (-(K:ℤ)*2^m)*2^k=-(K:ℤ)*2^(m+k) by rw[pow_add];ring]
    exact H.1
  · apply (Int.ediv_le_iff_le_mul hD).mpr
    rw[show (K:ℤ)*2^m*2^k=(K:ℤ)*2^(m+k) by rw[pow_add];ring]
    exact lt_of_le_of_lt H.2 (by omega)

def diagonalDyadicEntropy (ν:Measure ℝ)(K:ℕ){κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(m:ℕ):ℝ:=
  ∑i∈diagonalDyadicIndices K m,diagonalEntropyCell ν I D (diagonalDyadicCell K m i)
def diagonalDyadicException (ν:Measure ℝ)(K:ℕ){κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(m k:ℕ):ℝ:=
  ∑i∈diagonalDyadicIndices K m,ν.real (diagonalEntropyExceptional ν
    (diagonalDyadicChildren K m k i) (diagonalDyadicCell K (m+k)) I D (diagonalDyadicCell K m i))

theorem diagonalDyadicEntropy_step (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    {κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(hD:∀i∈I,MeasurableSet (D i))
    (hDd:(↑I:Set κ).PairwiseDisjoint D)(m k:ℕ):
    diagonalEntropyC*diagonalDyadicException ν K I D m k≤
      diagonalDyadicEntropy ν K I D m-diagonalDyadicEntropy ν K I D (m+k):=by
  unfold diagonalDyadicException diagonalDyadicEntropy
  rw[Finset.mul_sum]
  have H:=Finset.sum_le_sum (fun i (_:i∈diagonalDyadicIndices K m)=>
    diagonalEntropy_exception_step ν (diagonalDyadicChildren K m k i) (diagonalDyadicCell K (m+k)) I D
      (diagonalDyadicCell K m i) (fun j _=>diagonalDyadicCell_measurable K (m+k) j)
      hD (diagonalDyadicChildren_disjoint K m k i) hDd (diagonalDyadicChildren_cover K m k i))
  rw[Finset.sum_sub_distrib] at H
  have he:(∑i∈diagonalDyadicIndices K m,∑j∈diagonalDyadicChildren K m k i,
      diagonalEntropyCell ν I D (diagonalDyadicCell K (m+k) j))=
      ∑j∈diagonalDyadicIndices K (m+k),diagonalEntropyCell ν I D (diagonalDyadicCell K (m+k) j):=by
    unfold diagonalDyadicChildren
    apply Finset.sum_fiberwise_of_maps_to
    intro j hj
    exact diagonalDyadicChildren_parent_mem K m k hj
  rwa[he] at H

theorem diagonalDyadicEntropy_bounds (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    {κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(hD:∀i∈I,MeasurableSet (D i))
    (hDd:(↑I:Set κ).PairwiseDisjoint D)(hCov:⋃i∈I,D i=Set.univ)(m:ℕ):
    0≤diagonalDyadicEntropy ν K I D m∧diagonalDyadicEntropy ν K I D m≤ν.real univ*Real.log I.card:=by
  unfold diagonalDyadicEntropy
  have h (i:ℤ):=diagonalEntropyCell_bounds ν I D hD hDd hCov (diagonalDyadicCell K m i) (diagonalDyadicCell_measurable K m i)
  refine ⟨Finset.sum_nonneg (fun i _=>(h i).1),?_⟩
  have H:=Finset.sum_le_sum (fun i (_:i∈diagonalDyadicIndices K m)=>(h i).2)
  rw[←Finset.sum_mul,←diagonal_measureReal_partition ν _ _ (fun i _=>diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_disjoint K m),diagonalDyadicCell_cover K m] at H
  have hI:I.Nonempty:=by
    by_contra hI
    rw[Finset.not_nonempty_iff_eq_empty.mp hI] at hCov
    simp at hCov
    exact Set.empty_ne_univ hCov
  exact H.trans (mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _))
    (Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hI)))

theorem diagonalDyadicEntropy_antitone (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    {κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(hD:∀i∈I,MeasurableSet (D i))
    (hDd:(↑I:Set κ).PairwiseDisjoint D):
    Antitone (diagonalDyadicEntropy ν K I D):=by
  intro m n hmn
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hmn
  have H:=diagonalDyadicEntropy_step ν K I D hD hDd m k
  have hE:0≤diagonalDyadicException ν K I D m k:=Finset.sum_nonneg fun _ _=>measureReal_nonneg
  linarith[mul_nonneg diagonalEntropyC_pos.le hE]

/-- Actual CFJLZ (3.10) finite-scale entropy: all exceptional
masses of the genuine dyadic cells controlled by k log card(D).
The bounded spatial window is arbitrary, independent of N. -/
theorem diagonalDyadicEntropy_all (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    {κ:Type*}(I:Finset κ)(D:κ→Set ℝ)(hD:∀i∈I,MeasurableSet (D i))
    (hDd:(↑I:Set κ).PairwiseDisjoint D)(hCov:⋃i∈I,D i=Set.univ)(N k:ℕ):
    (∑m∈Finset.range N,diagonalDyadicException ν K I D m k)≤
      (k:ℝ)*(ν.real univ*Real.log I.card)/diagonalEntropyC:=
  diagonal_entropy_exception_sum _ _ _ (diagonalDyadicEntropy_bounds ν K I D hD hDd hCov)
    (diagonalDyadicEntropy_antitone ν K I D hD hDd) N k (fun m=>diagonalDyadicEntropy_step ν K I D hD hDd m k)
end
end R532
