module
public import R532.ActualDiagonalEntropyTelescope
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

theorem diagonal_measureReal_partition {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {ι:Type*}(S:Finset ι)(Q:ι→Set Ω)(hQ:∀i∈S,MeasurableSet (Q i))
    (hD:(↑S:Set ι).PairwiseDisjoint Q):
    ν.real (⋃i∈S,Q i)=∑i∈S,ν.real (Q i):=by
  unfold Measure.real
  rw[measure_biUnion_finset hD hQ,ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)]

def diagonalConditional {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)(Q D:Set Ω):ℝ:=
  ν.real (Q∩D)/ν.real Q

theorem diagonalConditional_nonneg {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)(Q D:Set Ω):
    0≤diagonalConditional ν Q D:=div_nonneg measureReal_nonneg measureReal_nonneg

theorem diagonalConditional_mass {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν](Q D:Set Ω):
    ν.real Q*diagonalConditional ν Q D=ν.real (Q∩D):=by
  unfold diagonalConditional
  by_cases h:ν.real Q=0
  · have H:ν.real (Q∩D)≤ν.real Q:=measureReal_mono Set.inter_subset_left
    have H':ν.real (Q∩D)=0:=le_antisymm (H.trans_eq h) measureReal_nonneg
    simp[h,H']
  · field_simp

theorem diagonalConditional_sum {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {κ:Type*}(I:Finset κ)(D:κ→Set Ω)(hD:∀k∈I,MeasurableSet (D k))
    (hDisj:(↑I:Set κ).PairwiseDisjoint D)(hCover:⋃k∈I,D k=Set.univ)
    (Q:Set Ω)(hQ:MeasurableSet Q)(hPos:0<ν.real Q):
    ∑k∈I,diagonalConditional ν Q (D k)=1:=by
  have hD':(↑I:Set κ).PairwiseDisjoint (fun k=>Q∩D k):=by
    intro i hi j hj hne
    exact (hDisj hi hj hne).mono (inter_subset_right) (inter_subset_right)
  have H:=diagonal_measureReal_partition ν I (fun k=>Q∩D k) (fun k hk=>hQ.inter (hD k hk)) hD'
  have he:(⋃k∈I,Q∩D k)=Q:=by simp_rw[←Set.inter_iUnion];rw[hCover,inter_univ]
  rw[he] at H
  unfold diagonalConditional
  rw[←Finset.sum_div,H.symm,div_self hPos.ne']

theorem diagonalConditional_parent {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {ι:Type*}(P:Finset ι)(C:ι→Set Ω)(hC:∀i∈P,MeasurableSet (C i))
    (hDisj:(↑P:Set ι).PairwiseDisjoint C)(Q D:Set Ω)(hD:MeasurableSet D)(hCover:⋃i∈P,C i=Q):
    (∑i∈P,ν.real (C i)*diagonalConditional ν (C i) D)=ν.real Q*diagonalConditional ν Q D:=by
  simp_rw[diagonalConditional_mass]
  have hDisj':(↑P:Set ι).PairwiseDisjoint (fun i=>C i∩D):=by
    intro i hi j hj hne
    exact (hDisj hi hj hne).mono inter_subset_left inter_subset_left
  have H:=diagonal_measureReal_partition ν P (fun i=>C i∩D) (fun i hi=>(hC i hi).inter hD) hDisj'
  rw[show (⋃i∈P,C i∩D)=(⋃i∈P,C i)∩D by simp_rw [iUnion_inter],hCover] at H
  exact H.symm

def diagonalEntropyCell {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)
    {κ:Type*}(I:Finset κ)(D:κ→Set Ω)(Q:Set Ω):ℝ:=
  ν.real Q*diagonalEntropy I (diagonalConditional ν Q ∘ D)

theorem diagonalEntropyCell_bounds {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {κ:Type*}(I:Finset κ)(D:κ→Set Ω)(hD:∀k∈I,MeasurableSet (D k))
    (hDisj:(↑I:Set κ).PairwiseDisjoint D)(hCover:⋃k∈I,D k=Set.univ)
    (Q:Set Ω)(hQ:MeasurableSet Q):
    0≤diagonalEntropyCell ν I D Q∧diagonalEntropyCell ν I D Q≤ν.real Q*Real.log I.card:=by
  by_cases hz:ν.real Q=0
  · simp[diagonalEntropyCell,hz]
  have hp:0<ν.real Q:=lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have H:=diagonalEntropy_bounds I (fun k=>diagonalConditional ν Q (D k))
    (fun k _=>diagonalConditional_nonneg ν Q (D k)) (diagonalConditional_sum ν I D hD hDisj hCover Q hQ hp)
  exact ⟨mul_nonneg hp.le H.1,mul_le_mul_of_nonneg_left H.2 hp.le⟩

def diagonalEntropyExceptional {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)
    {ι κ:Type*}(P:Finset ι)(C:ι→Set Ω)(I:Finset κ)(D:κ→Set Ω)(Q:Set Ω):Set Ω:=
  ⋃i∈P,⋃k∈I,if 2*diagonalConditional ν Q (D k)<diagonalConditional ν (C i) (D k)
    then C i∩D k else ∅

theorem diagonalEntropy_exception_step {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {ι κ:Type*}(P:Finset ι)(C:ι→Set Ω)(I:Finset κ)(D:κ→Set Ω)(Q:Set Ω)
    (hC:∀i∈P,MeasurableSet (C i))(hD:∀k∈I,MeasurableSet (D k))
    (hCd:(↑P:Set ι).PairwiseDisjoint C)(hDd:(↑I:Set κ).PairwiseDisjoint D)
    (hCover:⋃i∈P,C i=Q):
    diagonalEntropyC*ν.real (diagonalEntropyExceptional ν P C I D Q)≤
      diagonalEntropyCell ν I D Q-∑i∈P,diagonalEntropyCell ν I D (C i):=by
  let E:ι→κ→Set Ω:=fun i k=>if 2*diagonalConditional ν Q (D k)<diagonalConditional ν (C i) (D k)
    then C i∩D k else ∅
  have hEsub(i:ι)(k:κ):E i k⊆C i∩D k:=by dsimp[E];split <;> simp
  have hEm(i:ι)(hi:i∈P)(k:κ)(hk:k∈I):MeasurableSet (E i k):=by
    dsimp[E]
    split
    · exact (hC i hi).inter (hD k hk)
    · exact MeasurableSet.empty
  have hErow:∀i∈P,(↑I:Set κ).PairwiseDisjoint (E i):=by
    intro i hi k hk l hl hn
    exact (hDd hk hl hn).mono ((hEsub i k).trans inter_subset_right) ((hEsub i l).trans inter_subset_right)
  have hEcol:(↑P:Set ι).PairwiseDisjoint (fun i=>⋃k∈I,E i k):=by
    intro i hi j hj hn
    apply (hCd hi hj hn).mono
    all_goals
      apply iUnion₂_subset
      intro k hk
      exact (hEsub _ k).trans inter_subset_left
  have hR:(ν.real (diagonalEntropyExceptional ν P C I D Q))=
      ∑i∈P,∑k∈I,if 2*diagonalConditional ν Q (D k)<diagonalConditional ν (C i) (D k)
        then ν.real (C i)*diagonalConditional ν (C i) (D k) else 0:=by
    change ν.real (⋃i∈P,⋃k∈I,E i k)=_
    have HH:∀i∈P,MeasurableSet (⋃k∈I,E i k):=fun i hi=>MeasurableSet.biUnion I.countable_toSet (fun k hk=>hEm i hi k hk)
    rw[diagonal_measureReal_partition ν P (fun i=>⋃k∈I,E i k) HH hEcol]
    apply Finset.sum_congr rfl
    intro i hi
    rw[diagonal_measureReal_partition ν I _ (hEm i hi) (hErow i hi)]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp[E]
    split
    · exact (diagonalConditional_mass ν (C i) (D k)).symm
    · simp
  rw[hR]
  apply diagonalEntropy_parent_step P I (fun i=>ν.real (C i)) (fun i k=>diagonalConditional ν (C i) (D k))
    (ν.real Q) (fun k=>diagonalConditional ν Q (D k)) (fun _ _=>measureReal_nonneg)
    (fun i _ k _=>diagonalConditional_nonneg ν (C i) (D k)) measureReal_nonneg
    (fun k _=>diagonalConditional_nonneg ν Q (D k))
  · rw[←hCover,diagonal_measureReal_partition ν P C hC hCd]
  · intro k hk
    exact diagonalConditional_parent ν P C hC hCd Q (D k) (hD k hk) hCover
end
end R532
