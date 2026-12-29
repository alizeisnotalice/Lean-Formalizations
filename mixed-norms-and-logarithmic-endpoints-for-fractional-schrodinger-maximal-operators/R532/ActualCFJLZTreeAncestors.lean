module
public import R532.ActualCFJLZDeletionCount

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

abbrev FrequencyNode := ℕ×ℕ

def BetaFrequencyTree.validNode (T:BetaFrequencyTree)(I:FrequencyNode):Prop :=
  I.1 ≤ T.depth ∧ I.2<T.nodeCount I.1

def BetaFrequencyTree.nodeInterval (T:BetaFrequencyTree)(I:FrequencyNode):Set ℝ :=
  T.interval I.1 I.2

def BetaFrequencyTree.ancestor (T:BetaFrequencyTree)(I J:FrequencyNode):Prop :=
  I.1 ≤ J.1 ∧ I.2/T.branching^(J.1-I.1)=J.2

theorem BetaFrequencyTree.ancestor_refl (T:BetaFrequencyTree)(I:FrequencyNode):T.ancestor I I:=by
  simp [BetaFrequencyTree.ancestor]

theorem BetaFrequencyTree.ancestor_trans (T:BetaFrequencyTree){I J Q:FrequencyNode}
    (hIJ:T.ancestor I J)(hJQ:T.ancestor J Q):T.ancestor I Q:=by
  refine ⟨hIJ.1.trans hJQ.1,?_⟩
  have h1:=hIJ.1
  have h2:=hJQ.1
  have H:Q.1-I.1=(J.1-I.1)+(Q.1-J.1):=by omega
  rw [H,pow_add,←Nat.div_div_eq_div_mul,hIJ.2,hJQ.2]

theorem BetaFrequencyTree.ancestor_antisymm (T:BetaFrequencyTree){I J:FrequencyNode}
    (hIJ:T.ancestor I J)(hJI:T.ancestor J I):I=J:=by
  have he:I.1=J.1:=le_antisymm hIJ.1 hJI.1
  have hh:J.1-I.1=0:=by omega
  apply Prod.ext he
  simpa only [hh,pow_zero,Nat.div_one] using hIJ.2

theorem BetaFrequencyTree.ancestor_block (T:BetaFrequencyTree){I J:FrequencyNode}
    (h:T.ancestor I J):T.block I.1 I.2⊆T.block J.1 J.2:=by
  intro i hi
  have hq:=T.block_quotient _ _ i hi
  have hP:0<T.branching^J.1:=pow_pos (show 0<T.branching by have:=T.branching_ge;omega) _
  have h1:=h.1
  have he:J.1=I.1+(J.1-I.1):=by omega
  have hquot:i/T.branching^J.1=J.2:=by
    conv_lhs=>rw [he,pow_add,←Nat.div_div_eq_div_mul,hq,h.2]
  exact ⟨(Nat.le_div_iff_mul_le hP).mp (by rw [hquot]),(Nat.div_lt_iff_lt_mul hP).mp (by rw [hquot];omega)⟩

theorem BetaFrequencyTree.scale_ancestor (T:BetaFrequencyTree){I J:FrequencyNode}
    (h:I.1 ≤ J.1)(hJ:J.1 ≤ T.depth):
    T.scale I.1=T.scale J.1*(T.branching:ℝ)^(J.1-I.1):=by
  unfold BetaFrequencyTree.scale
  rw [←pow_add]
  congr 1
  omega

theorem BetaFrequencyTree.ancestor_interval (T:BetaFrequencyTree){I J:FrequencyNode}
    (h:T.ancestor I J)(hJ:J.1 ≤ T.depth):T.nodeInterval I⊆T.nodeInterval J :=by
  have hlo:J.2*T.branching^(J.1-I.1) ≤ I.2:=
    (Nat.le_div_iff_mul_le (pow_pos (show 0<T.branching by have:=T.branching_ge;omega) _)).mp (by rw [h.2])
  have hhi:I.2<(J.2+1)*T.branching^(J.1-I.1):=
    (Nat.div_lt_iff_lt_mul (pow_pos (show 0<T.branching by have:=T.branching_ge;omega) _)).mp (by rw [h.2];omega)
  have hlo':(J.2:ℝ)*(T.branching:ℝ)^(J.1-I.1) ≤ I.2:=by exact_mod_cast hlo
  have hhi':(I.2:ℝ)+1 ≤ ((J.2:ℝ)+1)*(T.branching:ℝ)^(J.1-I.1):=by exact_mod_cast (Nat.succ_le_of_lt hhi)
  have hScale:=T.scale_ancestor h.1 hJ
  have hS:=T.scale_pos I.1
  have hT:=T.scale_pos J.1
  apply Set.Ico_subset_Ico
  · unfold BetaFrequencyTree.left
    apply add_le_add le_rfl
    apply (div_le_div_iff₀ hT hS).mpr
    rw [hScale]
    nlinarith only [mul_le_mul_of_nonneg_right hlo' hT.le]
  · unfold BetaFrequencyTree.right
    apply add_le_add le_rfl
    apply (div_le_div_iff₀ hS hT).mpr
    rw [hScale]
    nlinarith only [mul_le_mul_of_nonneg_right hhi' hT.le]

theorem BetaFrequencyTree.node_disjoint_sameLevel (T:BetaFrequencyTree){r k l:ℕ}(hne:k≠l):
    Disjoint (T.interval r k) (T.interval r l) :=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hS:=T.scale_pos r
  change T.left r k ≤ x ∧ x<T.right r k at hx
  change T.left r l ≤ x ∧ x<T.right r l at hy
  unfold BetaFrequencyTree.left BetaFrequencyTree.right at *
  rcases lt_or_gt_of_ne hne with h|h
  · have h':(k:ℝ)+1 ≤ l:=by exact_mod_cast Nat.succ_le_of_lt h
    have H:4*((k:ℝ)+1)/T.scale r ≤ 4*(l:ℝ)/T.scale r:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) hS.le
    linarith only [hx.2,hy.1,H]
  · have h':(l:ℝ)+1 ≤ k:=by exact_mod_cast Nat.succ_le_of_lt h
    have H:4*((l:ℝ)+1)/T.scale r ≤ 4*(k:ℝ)/T.scale r:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) hS.le
    linarith only [hy.2,hx.1,H]

/-- Actual half-open L-adic intervals are laminar, including touching
endpoints: every pair is nested or disjoint. -/
theorem BetaFrequencyTree.node_laminar (T:BetaFrequencyTree){I J:FrequencyNode}
    (hI:I.1 ≤ T.depth)(hJ:J.1 ≤ T.depth):
    T.ancestor I J ∨ T.ancestor J I ∨ Disjoint (T.nodeInterval I) (T.nodeInterval J):=by
  wlog h:I.1 ≤ J.1 generalizing I J
  · have H:=this hJ hI (by omega : J.1 ≤ I.1)
    rcases H with H|H|H
    · exact Or.inr (Or.inl H)
    · exact Or.inl H
    · exact Or.inr (Or.inr H.symm)
  let k:=I.2/T.branching^(J.1-I.1)
  let Q:FrequencyNode:=(J.1,k)
  have hIQ:T.ancestor I Q:=⟨h,rfl⟩
  by_cases he:k=J.2
  · exact Or.inl ⟨h,he⟩
  · exact Or.inr (Or.inr ((T.node_disjoint_sameLevel he).mono (T.ancestor_interval hIQ hJ) subset_rfl))

def maximalFrequencyRecords (T:BetaFrequencyTree)(F:Finset FrequencyNode):Finset FrequencyNode:=
  F.filter (fun I=>¬∃J∈F,I≠J ∧ T.ancestor I J)

theorem maximalFrequencyRecords_cover (T:BetaFrequencyTree)(F:Finset FrequencyNode)
    (I:FrequencyNode)(hI:I∈F):
    ∃J∈maximalFrequencyRecords T F,T.ancestor I J :=by
  let G:=F.filter (fun J=>T.ancestor I J)
  have hG:G.Nonempty:=⟨I,Finset.mem_filter.mpr ⟨hI,T.ancestor_refl I⟩⟩
  obtain ⟨J,hJ,hmax⟩:=Finset.exists_max_image G Prod.fst hG
  have H:=Finset.mem_filter.mp hJ
  refine ⟨J,Finset.mem_filter.mpr ⟨H.1,?_⟩,H.2⟩
  rintro ⟨Q,hQ,hne,hJQ⟩
  have hQG:Q∈G:=Finset.mem_filter.mpr ⟨hQ,T.ancestor_trans H.2 hJQ⟩
  have hf:Q.1 ≤ J.1:=hmax Q hQG
  have hh:J.1=Q.1:=le_antisymm hJQ.1 hf
  have hx:Q.1-J.1=0:=by omega
  have H2:=hJQ.2
  rw [hx,pow_zero,Nat.div_one] at H2
  exact hne (Prod.ext hh H2)

theorem maximalFrequencyRecords_disjoint (T:BetaFrequencyTree)(F:Finset FrequencyNode)
    (hF:∀I∈F,I.1 ≤ T.depth):
    (↑(maximalFrequencyRecords T F):Set FrequencyNode).PairwiseDisjoint T.nodeInterval :=by
  intro I hI J hJ hne
  have hi:=Finset.mem_filter.mp hI
  have hj:=Finset.mem_filter.mp hJ
  rcases T.node_laminar (hF _ hi.1) (hF _ hj.1) with H|H|H
  · exact (hi.2 ⟨J,hj.1,hne,H⟩).elim
  · exact (hj.2 ⟨I,hi.1,hne.symm,H⟩).elim
  · exact H

end R532.CFJLZSelection
