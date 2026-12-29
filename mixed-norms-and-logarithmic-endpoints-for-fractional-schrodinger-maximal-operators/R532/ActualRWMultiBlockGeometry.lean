module
public import R532.ActualRWMultiIntervals
public import R532.ActualRWMultiSemiBlock

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4000000

theorem rwMulti_coarse_rw (a:ℕ):coarseLabel a=R532.rwParent (2^a):=by
  funext p
  simp [coarseLabel,gridBase,R532.rwParent]

theorem rwMulti_local_rw (a:ℕ):localLabel a=R532.rwTubeRemainder (2^a):=by
  funext p
  simp [localLabel,gridBase,R532.rwTubeRemainder]

theorem rwMulti_scale_total (T:ℕ) (L:List ℕ):
    rwMultiTotal (L.map (T*·))=T*rwMultiTotal L:=by
  induction L with
  |nil=>simp [rwMultiTotal]
  |cons m L ih=>simp [rwMultiTotal,ih,Nat.mul_add]

theorem rwMulti_scale_suffix (T:ℕ) (L:List ℕ) (j:ℕ):
    rwMultiSuffix (L.map (T*·)) j=T*rwMultiSuffix L j:=by
  induction j generalizing L with
  |zero=>simp [rwMultiSuffix]
  |succ j ih=>
    cases L with
    |nil=>simp [rwMultiSuffix]
    |cons m L=>simp only [List.map_cons,rwMultiSuffix_cons,ih,Nat.mul_add]

theorem rwMulti_scale_block (T:ℕ) (L:List ℕ) (j:ℕ):
    rwMultiBlock (L.map (T*·)) j=T*rwMultiBlock L j:=by
  induction j generalizing L with
  |zero=>cases L <;> simp [rwMultiBlock,List.getD]
  |succ j ih=>
    cases L with
    |nil=>simp [rwMultiBlock]
    |cons m L=>simpa only [rwMultiBlock,List.map_cons,List.getD_cons_succ] using ih L

theorem rwMulti_suffix_le_total (L:List ℕ) (j:ℕ):rwMultiSuffix L j ≤ rwMultiTotal L:=by
  induction j generalizing L with
  |zero=>simp [rwMultiSuffix]
  |succ j ih=>
    cases L with
    |nil=>simp [rwMultiSuffix,rwMultiTotal]
    |cons m L=>
      simp only [rwMultiSuffix_cons,rwMultiTotal]
      have H:=ih L
      omega

theorem rwMulti_suffix_step (L:List ℕ){j:ℕ} (hj:j < L.length):
    rwMultiSuffix L (j+1)=rwMultiSuffix L j+rwMultiBlock L j:=by
  induction j generalizing L with
  |zero=>cases L <;> simp [rwMultiSuffix,rwMultiBlock] at *
  |succ j ih=>
    cases L with
    |nil=>simp at hj
    |cons m L=>
      have hj':j < L.length:=by simpa using hj
      have H:=ih L hj'
      simp only [rwMultiBlock] at H
      simp only [rwMultiSuffix_cons,rwMultiBlock,List.getD_cons_succ]
      omega

/-- Uniform physical block reference inherits genuine uniformity at
the exact selected block-list suffix depths. -/
theorem rwMulti_scaled_reference_uniform {T N:ℕ}{L:List ℕ}
    (hTotal:rwMultiTotal L=N) (P:Finset GridPoint)
    (hU:∀j ≤ N,R532.rwUniformAt P ((2^T)^(N-j))):
    ∀j ≤ (L.map (T*·)).length,rwMultiUniform P (rwMultiSuffix (L.map (T*·)) j):=by
  intro j hj
  rw [rwMultiUniform_rw,rwMulti_scale_suffix,pow_mul]
  let a:=rwMultiSuffix L j
  have ha:a ≤ N:=by rw [←hTotal];exact rwMulti_suffix_le_total L j
  have H:=hU (N-a) (Nat.sub_le _ _)
  rw [show N-(N-a)=a by omega] at H
  exact H

/-- The selected scale chart of a structured interval is exactly its
genuine local point family from the physical branching dictionary. -/
theorem rwMulti_block_reference_eq {T N:ℕ}{L:List ℕ}{j c d:ℕ}
    (hcd:c ≤ d) (hd:d ≤ N)
    (hEnd:rwMultiSuffix L j=N-d) (hBlock:rwMultiBlock L j=d-c)
    (P:Finset GridPoint) (q:GridPoint):
    rwMultiLocal P (L.map (T*·)) j q=R532.rwBranchLocalNodes (2^T) N P c d q:=by
  unfold rwMultiLocal R532.rwBranchLocalNodes R532.rwBranchNodes pointFiber
  rw [rwMulti_scale_suffix,rwMulti_scale_block,hEnd,hBlock,rwMulti_coarse_rw,rwMulti_coarse_rw,rwMulti_local_rw,pow_mul,pow_mul]

theorem rwMulti_parent_reference_eq {T N:ℕ}{L:List ℕ}{j c:ℕ}
    (hEnd:rwMultiSuffix L (j+1)=N-c) (P:Finset GridPoint):
    rwMultiParent P (L.map (T*·)) j=R532.rwBranchNodes (2^T) N P c:=by
  unfold rwMultiParent R532.rwBranchNodes
  rw [rwMulti_scale_suffix,hEnd,rwMulti_coarse_rw,pow_mul]

theorem rwMultiLocal_mono {P Q:Finset GridPoint} (h:Q⊆P) (L:List ℕ) (j:ℕ) (q:GridPoint):
    rwMultiLocal Q L j q⊆rwMultiLocal P L j q:=
  Finset.image_subset_image (rwMulti_pointFiber_subset _ (Finset.image_subset_image h) q)

theorem rwMultiParent_mono {P Q:Finset GridPoint} (h:Q⊆P) (L:List ℕ) (j:ℕ):
    rwMultiParent Q L j⊆rwMultiParent P L j:=Finset.image_subset_image h

theorem rwMultiParent_nonempty {P:Finset GridPoint} (h:P.Nonempty) (L:List ℕ) (j:ℕ):
    (rwMultiParent P L j).Nonempty:=h.image _

/-- Actual good interval count is bounded solely by the minimum
relative length, independent of the total number of fine levels. -/
theorem rwMulti_interval_count {F:Finset (ℕ×ℕ)}{N:ℕ} (hN:0 < N){τ:ℝ} (hτ:0 < τ)
    (hF:∀p∈F,p.1 ≤ p.2 ∧ p.2 ≤ N ∧ τ*N ≤ (p.2:ℝ)-p.1)
    (hD:(↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ))):
    (F.card:ℝ) ≤ 1/τ:=by
  have hC:((R532.rwBranchStages F).card:ℝ) ≤ N:=by
    exact_mod_cast (Finset.card_le_card (R532.rwBranchStages_sub F N (fun p hp=>(hF p hp).2.1))).trans_eq (Finset.card_range N)
  rw [R532.rwBranchStages_card F hD,Nat.cast_sum] at hC
  have hEq:∑p∈F,((p.2-p.1:ℕ):ℝ)=∑p∈F,((p.2:ℝ)-p.1):=
    Finset.sum_congr rfl fun p hp=>Nat.cast_sub (hF p hp).1
  rw [hEq] at hC
  have hLow:(F.card:ℝ)*(τ*N) ≤ ∑p∈F,((p.2:ℝ)-p.1):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun p hp=>(hF p hp).2.2)
  apply (le_div_iff₀ hτ).2
  have hNp:0<(N:ℝ):=by exact_mod_cast hN
  apply le_of_mul_le_mul_right _ hNp
  exact (by ring : (F.card:ℝ)*τ*N=(F.card:ℝ)*(τ*N)).le.trans ((hLow.trans hC).trans_eq (one_mul _).symm)

end
end R532.OS29
