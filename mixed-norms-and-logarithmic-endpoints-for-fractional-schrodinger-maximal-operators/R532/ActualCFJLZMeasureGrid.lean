module
public import R532.ActualCFJLZColor

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzLeafWeight (μ:Measure (ℝ×ℝ))(P:Set (ℝ×ℝ))(A:ℝ)(k i:ℕ):ℝ:=
  if i<4^k then μ.real (P∩cfjlzGridCell k i)/A else 0

theorem cfjlzLeafWeight_nonneg (μ:Measure (ℝ×ℝ))(P:Set (ℝ×ℝ)){A:ℝ}(hA:0<A)(k i:ℕ):
    0≤cfjlzLeafWeight μ P A k i:=by
  unfold cfjlzLeafWeight
  split_ifs <;> positivity

theorem cfjlzLeafWeight_lt_one {μ:Measure (ℝ×ℝ)} [IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}{A:ℝ}(hA:0<A){k:ℕ}
    (hMass:∀i<4^k,μ.real (P∩cfjlzGridCell k i)<A)(i:ℕ):
    cfjlzLeafWeight μ P A k i<1:=by
  unfold cfjlzLeafWeight
  split_ifs with h
  · exact (div_lt_one hA).2 (hMass i h)
  · norm_num

theorem cfjlzLeafWeight_sum {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P){A:ℝ}(k:ℕ)
    {S:Finset ℕ}(hS:∀i∈S,i<4^k):
    (∑ i∈S,cfjlzLeafWeight μ P A k i)=μ.real (⋃ i∈S,P∩cfjlzGridCell k i)/A:=by
  have hd:PairwiseDisjoint (↑S:Set ℕ) (fun i=>P∩cfjlzGridCell k i):=by
    intro i hi j hj hij
    exact (cfjlzGridCell_disjoint (hS i hi) (hS j hj) hij).mono inter_subset_right inter_subset_right
  rw [measureReal_biUnion_finset hd (fun i hi=>hP.inter (cfjlzGridCell_measurable k i)),Finset.sum_div]
  exact Finset.sum_congr rfl (fun i hi=>by simp only [cfjlzLeafWeight,if_pos (hS i hi)])

theorem cfjlzLeafWeight_total {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P)
    (hPsub:P⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1){A:ℝ}(k:ℕ):
    cfjlzPrefix (cfjlzLeafWeight μ P A k) (4^k)=μ.real P/A:=by
  unfold cfjlzPrefix
  rw [cfjlzLeafWeight_sum hP k (fun i hi=>Finset.mem_range.mp hi)]
  congr 1
  rw [←inter_iUnion₂,cfjlzGridCell_cover,inter_eq_left.mpr hPsub]

theorem cfjlzLeafWeight_ancestor {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P){A:ℝ}(hA:0<A){k l p:ℕ}(hp:p<4^k):
    (∑ i∈Finset.Ico (p*4^l) ((p+1)*4^l),cfjlzLeafWeight μ P A (k+l) i)
      ≤ μ.real (P∩cfjlzGridCell k p)/A:=by
  have hS:∀i∈Finset.Ico (p*4^l) ((p+1)*4^l),i<4^(k+l):=by
    intro i hi
    rw [pow_add]
    exact (Finset.mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right _ (by omega))
  rw [cfjlzLeafWeight_sum hP (k+l) hS]
  apply div_le_div_of_nonneg_right _ hA.le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨i,hi,hz⟩:=hz
  have hq:i/4^l=p:=by
    have H:i∈Set.Ico (p*4^l) ((p+1)*4^l):=Finset.mem_Ico.mp hi
    rw [←cfjlzGrid_descendants] at H
    exact H
  exact ⟨hz.1,hq ▸ cfjlzGridCell_ancestor_subset k l i hz.2⟩

/-- One actual point in the measured set from each selected positive-mass
fine square. The final one-of-nine selection retains global mass and the
same ancestor upper counts. -/
theorem cfjlzMeasureGrid_actual {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P)
    (hPsub:P⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1){A:ℝ}(hA:0<A){K:ℕ}
    (hMass:∀i<4^K,μ.real (P∩cfjlzGridCell K i)<A):
    ∃S:Finset ℕ,∃z:ℕ→ℝ×ℝ,
      (∀i∈S,i<4^K ∧ z i∈P∩cfjlzGridCell K i) ∧
      μ.real P/A≤9*(S.card:ℝ) ∧
      (∀i∈S,∀j∈S,i≠j→2/(2:ℝ)^K≤dist (z i) (z j)) ∧
      ∀k l p:ℕ,k+l=K→p<4^k→
        ((S.filter (fun i=>i/4^l=p)).card:ℝ)<1+μ.real (P∩cfjlzGridCell k p)/A:=by
  let w:=cfjlzLeafWeight μ P A K
  have h₀:=cfjlzLeafWeight_nonneg μ P hA K
  have h₁:=cfjlzLeafWeight_lt_one hA hMass
  let T:=cfjlzSelected w 0 (4^K)
  obtain ⟨c,hc⟩:=cfjlzGrid_largest_color K T
  let S:=T.filter (fun i=>cfjlzGridColor K i=c)
  have hS(i:ℕ)(hi:i∈S):i<4^K∧cfjlzRoundedBit w i=1:=by
    have H: i∈T:=(Finset.mem_filter.mp hi).1
    exact ⟨(cfjlzSelected_mem w 0 _ i).mp H |>.2.1,(cfjlzSelected_mem w 0 _ i).mp H |>.2.2⟩
  have hPoint(i:ℕ)(hi:i∈S):(P∩cfjlzGridCell K i).Nonempty:=by
    obtain ⟨hI,hBit⟩:=hS i hi
    have hPos:=cfjlzRoundedBit_positive_mass w h₀ i hBit
    unfold w cfjlzLeafWeight at hPos
    rw [if_pos hI] at hPos
    by_contra! he
    rw [he,measureReal_empty,zero_div] at hPos
    exact lt_irrefl _ hPos
  let z(i:ℕ):ℝ×ℝ:=if hi:i∈S then (hPoint i hi).choose else (0,0)
  have hz(i:ℕ)(hi:i∈S):z i∈P∩cfjlzGridCell K i:=by
    unfold z
    rw [dif_pos hi]
    exact (hPoint i hi).choose_spec
  refine ⟨S,z,fun i hi=>⟨(hS i hi).1,hz i hi⟩,?_,?_,?_⟩
  · have H:=cfjlzSelected_card_whole w h₀ h₁ (4^K)
    rw [show w=cfjlzLeafWeight μ P A K from rfl,cfjlzLeafWeight_total hP hPsub K] at H
    exact H.trans (by exact_mod_cast hc)
  · intro i hi j hj hij
    apply cfjlzGridColor_separated (hS i hi).1 (hS j hj).1 hij
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) (hz i hi).2 (hz j hj).2
  · intro k l p hkl hp
    let R:=cfjlzSelected w (p*4^l) ((p+1)*4^l)
    have hSub:S.filter (fun i=>i/4^l=p)⊆R:=by
      intro i hi
      obtain ⟨hiS,hiP⟩:=Finset.mem_filter.mp hi
      have H:i∈Set.Ico (p*4^l) ((p+1)*4^l):=by
        rw [←cfjlzGrid_descendants]
        exact hiP
      exact (cfjlzSelected_mem w _ _ _).2 ⟨H.1,H.2,(hS i hiS).2⟩
    have ha:p*4^l≤(p+1)*4^l:=Nat.mul_le_mul_right _ (Nat.le_succ p)
    have hCount:((S.filter (fun i=>i/4^l=p)).card:ℝ)≤R.card:=by exact_mod_cast Finset.card_le_card hSub
    have hR:= (cfjlzSelected_card_interval w h₀ h₁ ha).2
    have hM:=cfjlzLeafWeight_ancestor (μ:=μ) hP hA (l:=l) hp
    rw [hkl] at hM
    exact hCount.trans_lt (hR.trans_le (add_le_add le_rfl hM))

end
end R532
