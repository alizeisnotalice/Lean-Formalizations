module
public import R532.ActualRWWeightedCells

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def rwFineCount (T:Finset (ℤ×ℤ))(δ:ℝ)(p:ℤ×ℤ):ℕ:=
  (T.filter (rwSixIncidence δ δ p)).card

/-- The coarse count retains the original fine tube labels, so repeated
dyadic parents are counted with their actual multiplicity. -/
def rwCoarseCount (T:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(p:ℤ×ℤ):ℕ:=
  (T.filter (fun t=>rwSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t))).card

def rwFineIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ):ℝ:=
  ∑p∈P,w p*rwFineCount T δ p

def rwCoarseIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ):ℝ:=
  ∑p∈P,w p*rwCoarseCount T δ S p

theorem rwFineTubeSum_continuous (T:Finset (ℤ×ℤ))(δ:ℝ):
    Continuous (fun q:ℝ×ℝ=>rwFineTubeSum T δ q.1 q.2):=by
  unfold rwFineTubeSum
  apply continuous_finsetSum
  intro t ht
  exact rwFineBump.continuous.comp (by fun_prop)

theorem rwLowTubeSum_continuous (T:Finset (ℤ×ℤ))(δ S:ℝ):
    Continuous (fun q:ℝ×ℝ=>rwLowTubeSum T δ S q.1 q.2):=by
  unfold rwLowTubeSum
  apply continuous_finsetSum
  intro t ht
  exact continuous_const.mul (rwLowBump.continuous.comp (by fun_prop))

theorem rwFineTubeSum_le (T:Finset (ℤ×ℤ))(δ x y:ℝ):
    rwFineTubeSum T δ x y≤T.card:=by
  unfold rwFineTubeSum
  calc
    _≤∑t∈T,(1:ℝ):=Finset.sum_le_sum (fun _ _=>rwFineBump.le_one)
    _=_:=by simp

theorem rwLowTubeSum_le (T:Finset (ℤ×ℤ))(δ S x y:ℝ)(hS:0<S):
    rwLowTubeSum T δ S x y≤rwBumpMassRatio/S*T.card:=by
  unfold rwLowTubeSum
  calc
    _≤∑t∈T,rwBumpMassRatio/S:=Finset.sum_le_sum (fun _ _=>by
      simpa using mul_le_mul_of_nonneg_left rwLowBump.le_one (div_nonneg rwBumpMassRatio_pos.le hS.le))
    _=_:=by simp [nsmul_eq_mul,mul_comm]

theorem rwFine_row {δ:ℝ}(hδ:0<δ)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    (rwFineCount T δ p:ℝ)≤rwFineTubeSum T δ q.1 q.2:=by
  unfold rwFineCount rwFineTubeSum
  let U:=T.filter (rwSixIncidence δ δ p)
  have H(t:ℤ×ℤ)(ht:t∈U):
      rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=
    rwTube_fine_plateau hδ (hT t (Finset.mem_filter.mp ht).1) hP (Finset.mem_filter.mp ht).2 hq
  calc
    _=∑t∈U,(1:ℝ):=by simp [U]
    _=∑t∈U,rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ):=Finset.sum_congr rfl (fun t ht=>(H t ht).symm)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>rwFineBump.nonneg)

theorem rwCoarse_row {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwLowTubeSum T δ (S:ℝ) q.1 q.2≤rwBumpMassRatio/(S:ℝ)*rwCoarseCount T δ S p:=by
  unfold rwLowTubeSum rwCoarseCount
  let I:ℤ×ℤ→Prop:=fun t=>rwSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t)
  have hSr:0<(S:ℝ):=by exact_mod_cast hS
  let W:=rwBumpMassRatio/(S:ℝ)
  have hW:0≤W:=div_nonneg rwBumpMassRatio_pos.le hSr.le
  calc
    _≤∑t∈T,if I t then W else 0:=by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hi:I t
      · rw [if_pos hi]
        exact (mul_le_mul_of_nonneg_left rwLowBump.le_one hW).trans_eq (mul_one W)
      · rw [if_neg hi]
        have H:rwLowBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/((S:ℝ)*δ))=0:=by
          by_contra h
          exact hi (rwTube_low_incidence hδ hS (hT t ht) hq h)
        rw [H,mul_zero]
    _=W*(T.filter I).card:=by
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

theorem rwPointField_zero_of_outside {δ:ℝ}{P:Finset (ℤ×ℤ)}{z:ℝ×ℝ}
    (h:¬∃p∈P,z∈rwCellInterior δ p)(v:ℤ×ℤ→ℝ):
    rwPointField P v δ z=0:=by
  unfold rwPointField
  exact Finset.sum_eq_zero (fun p hp=>Set.indicator_of_notMem (fun hz=>h ⟨p,hp,hz⟩) _)

theorem rwFine_weighted_pointwise {δ:ℝ}(hδ:0<δ)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(z:ℝ×ℝ):
    rwPointField P (fun p=>w p*rwFineCount T δ p) δ z≤
      rwFineTubeSum T δ z.1 z.2*rwPointField P w δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz,mul_comm (w p)]
    exact mul_le_mul_of_nonneg_right (rwFine_row hδ T hT (hP p hp) (rwCellInterior_subset δ p hz)) (hW p hp)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero]

theorem rwCoarse_weighted_pointwise {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(P T:Finset (ℤ×ℤ))
    (w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(z:ℝ×ℝ):
    rwLowTubeSum T δ (S:ℝ) z.1 z.2*rwPointField P w δ z≤
      (rwBumpMassRatio/(S:ℝ))*rwPointField P (fun p=>w p*rwCoarseCount T δ S p) δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz]
    exact (mul_le_mul_of_nonneg_right (rwCoarse_row hδ hS T hT (rwCellInterior_subset δ p hz)) (hW p hp)).trans_eq (by ring)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero,mul_zero]

end
end R532
