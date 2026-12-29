module
public import R532.ActualWWTranslateBlocks

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

theorem wwFill_append_control {G J:Type*} [DecidableEq G] [AddCommGroup G]
    (I:Finset J)(K:J→Finset (Finset G))(a c:J→ℝ)
    (U P:Finset G)(q:G)
    (hU:∀j∈I,∀Q∈K j,((U∩Q).card:ℝ)≤a j+c j)
    (hCopy:∀j∈I,∀Q∈K j,((wwShift q P∩Q).card:ℝ)≤c j):
    let W:=wwShift q P\wwAllBad I K a U
    (Disjoint U W) ∧ ∀j∈I,∀Q∈K j,(((U∪W)∩Q).card:ℝ)≤a j+c j:=by
  classical
  intro W
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hW
    exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_union_left _ hx)
  · intro j hj Q hQ
    rw [Finset.union_inter_distrib_right]
    by_cases h: a j < ((U∩Q).card:ℝ)
    · have hEmpty:W∩Q=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzW,hzQ⟩:=Finset.mem_inter.mp hz
        exact (Finset.mem_sdiff.mp hzW).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j,hj,wwBlockBad_mem hQ h hzQ⟩))
      rw [hEmpty,Finset.union_empty]
      exact hU j hj Q hQ
    · calc
        _≤((U∩Q).card:ℝ)+((W∩Q).card:ℝ):=by exact_mod_cast Finset.card_union_le (U∩Q) (W∩Q)
        _≤a j+c j:=add_le_add (le_of_not_gt h)
          ((by exact_mod_cast Finset.card_le_card (show W∩Q ⊆ wwShift q P∩Q from fun z hz=> Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1,(Finset.mem_inter.mp hz).2⟩) :
            ((W∩Q).card:ℝ)≤((wwShift q P∩Q).card:ℝ)).trans (hCopy j hj Q hQ))

/-- Deterministic finite translation packing under true disjoint-scale
occupancy controls. At each step a translate adds >= half of P until
the target size is reached; saturated cells and repeated points are
excluded. The number of translates is controlled explicitly. -/
theorem wwFill_iter {G J:Type*} [DecidableEq G] [AddCommGroup G]
    (I:Finset J)(K:J→Finset (Finset G))(a b c:J→ℝ)
    (P S:Finset G)(hS:S.Nonempty)
    (hK:∀j∈I,(↑(K j):Set (Finset G)).PairwiseDisjoint id)
    (ha:∀j∈I,0 < a j)(hb:∀j∈I,0 ≤ b j)(hc:∀j∈I,0 ≤ c j)
    (hSize:∀j∈I,∀Q∈K j,(Q.card:ℝ)≤b j)
    (hCopy:∀q∈S,∀j∈I,∀Q∈K j,((wwShift q P∩Q).card:ℝ)≤c j)
    {T:ℝ}(hT:0 ≤ T)(hBudget:2*T*(1+∑j∈I,b j/a j)≤S.card)
    (m:ℕ):
    ∃A⊆S,∃U:Finset G,A.card ≤ m ∧U⊆A.biUnion (fun q=>wwShift q P)∧
      U.card≤ m*P.card ∧ (T ≤ U.card ∨ m*P.card ≤ 2*U.card) ∧
      ∀j∈I,∀Q∈K j,((U∩Q).card:ℝ)≤a j+c j:=by
  classical
  induction m with
  | zero=>
    refine ⟨∅,Finset.empty_subset _,∅,by simp,by simp,by simp,Or.inr (by simp),?_⟩
    intro j hj Q hQ
    simpa using add_nonneg (ha j hj).le (hc j hj)
  | succ m ih=>
    obtain ⟨A,hAS,U,hAm,hAU,hUm,hReach,hU⟩:=ih
    by_cases hBig:T≤U.card
    · exact ⟨A,hAS,U,hAm.trans (Nat.le_succ _),hAU,
        hUm.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),Or.inl hBig,hU⟩
    · have hNonneg:0 ≤ 1+∑j∈I,b j/a j:=by
        have H:0 ≤ ∑j∈I,b j/a j:=Finset.sum_nonneg (fun j hj=>div_nonneg (hb j hj) (ha j hj).le)
        linarith
      let B:=wwAllBad I K a U
      have hB:2*B.card≤S.card:=by
        have H:=wwAllBad_card I K a b U hK ha hb hSize
        change (B.card:ℝ)≤_ at H
        have H':(B.card:ℝ)≤T*(1+∑j∈I,b j/a j):=H.trans
          (mul_le_mul_of_nonneg_right (le_of_not_ge hBig) hNonneg)
        have H'':2*(B.card:ℝ)≤S.card:=(mul_le_mul_of_nonneg_left H' (by norm_num)).trans
          (by simpa only [mul_assoc] using hBudget)
        exact_mod_cast H''
      obtain ⟨q,hq,hqMass⟩:=wwShift_exists_avoid P S B hS hB
      let W:=wwShift q P\B
      obtain ⟨hDisj,hControl⟩:=wwFill_append_control I K a c U P q hU (hCopy q hq)
      change Disjoint U W at hDisj
      change ∀j∈I,∀Q∈K j,(((U∪W)∩Q).card:ℝ)≤a j+c j at hControl
      have hEq:(U∪W).card=U.card+W.card:=Finset.card_union_of_disjoint hDisj
      have hW:W.card≤P.card:=(Finset.card_le_card Finset.sdiff_subset).trans_eq (wwShift_card q P)
      have hA':insert q A⊆S:=Finset.insert_subset_iff.mpr ⟨hq,hAS⟩
      refine ⟨insert q A,hA',U∪W, (Finset.card_insert_le _ _).trans ?_,?_,?_,Or.inr ?_,hControl⟩
      · omega
      · intro x hx
        rcases Finset.mem_union.mp hx with hx|hx
        · obtain ⟨r,hr,hxr⟩:=Finset.mem_biUnion.mp (hAU hx)
          exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_insert_of_mem hr,hxr⟩
        · exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_insert_self _ _,(Finset.mem_sdiff.mp hx).1⟩
      · rw [hEq,Nat.succ_mul]
        omega
      · rw [hEq,Nat.succ_mul]
        rcases hReach with hBad|hGood
        · exact (hBig hBad).elim
        · change P.card≤2*W.card at hqMass
          omega

/-- Actual termination with a full target, no lower-bound probability
or target-equivalent filling assumption. -/
theorem ww_actual_translate_fill {G J:Type*} [DecidableEq G] [AddCommGroup G]
    (I:Finset J)(K:J→Finset (Finset G))(a b c:J→ℝ)
    (P S:Finset G)(hP:P.Nonempty)(hS:S.Nonempty)
    (hK:∀j∈I,(↑(K j):Set (Finset G)).PairwiseDisjoint id)
    (ha:∀j∈I,0 < a j)(hb:∀j∈I,0 ≤ b j)(hc:∀j∈I,0 ≤ c j)
    (hSize:∀j∈I,∀Q∈K j,(Q.card:ℝ)≤b j)
    (hCopy:∀q∈S,∀j∈I,∀Q∈K j,((wwShift q P∩Q).card:ℝ)≤c j)
    {T:ℝ}(hT:0 ≤ T)(hBudget:2*T*(1+∑j∈I,b j/a j)≤S.card):
    ∃A⊆S,∃U:Finset G,(A.card:ℝ)≤2*T/P.card+1∧U⊆A.biUnion (fun q=>wwShift q P)∧
      T≤U.card∧∀j∈I,∀Q∈K j,((U∩Q).card:ℝ)≤a j+c j:=by
  let m:=⌈2*T/P.card⌉₊
  have hP0:0 < (P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hP
  have hm:2*T/P.card≤ (m:ℝ):=Nat.le_ceil _
  have hm1:(m:ℝ)≤2*T/P.card+1:=(Nat.ceil_lt_add_one (by positivity : 0≤2*T/(P.card:ℝ))).le
  obtain ⟨A,hAS,U,hAm,hAU,hUC,hReach,hU⟩:=wwFill_iter I K a b c P S hS hK ha hb hc hSize hCopy hT hBudget m
  refine ⟨A,hAS,U,(by exact_mod_cast hAm : (A.card:ℝ) ≤ (m:ℝ)).trans hm1,hAU,?_,hU⟩
  rcases hReach with h|h
  · exact h
  · have h1:2*T≤(m:ℝ)*P.card:=(div_le_iff₀ hP0).1 hm
    have h2:(m:ℝ)*P.card≤2*(U.card:ℝ):=by exact_mod_cast h
    linarith

end
end R532
