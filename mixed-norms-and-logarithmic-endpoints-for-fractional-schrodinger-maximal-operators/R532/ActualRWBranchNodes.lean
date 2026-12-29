module
public import R532.ActualRWNestedUniformIncidence

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchNodes (S N:ℕ) (P:Finset (ℤ×ℤ)) (j:ℕ):Finset (ℤ×ℤ):=
  P.image (rwParent (S^(N-j)))

def rwBranchCount (S N:ℕ) (P:Finset (ℤ×ℤ)) (j:ℕ):ℕ:=
  (rwBranchNodes S N P j).card

theorem rwBranchCount_pos {S N:ℕ}{P:Finset (ℤ×ℤ)}(hP:P.Nonempty) (j:ℕ):
    0 < rwBranchCount S N P j:=Finset.card_pos.mpr (hP.image _)

theorem rwBranchNodes_nested {S N j k:ℕ}(hS:0 < S) (hjk:j ≤ k) (hk:k ≤ N)
    (P:Finset (ℤ×ℤ)):
    (rwBranchNodes S N P k).image (rwParent (S^(k-j)))=rwBranchNodes S N P j:=by
  unfold rwBranchNodes
  rw [Finset.image_image]
  congr 1
  funext p
  rw [Function.comp_apply,rwParent_compose (by positivity) (by positivity),←pow_add,
    show N-k+(k-j)=N-j by omega]

theorem rwBranchCount_mono {S N j k:ℕ}(hS:0 < S) (hjk:j ≤ k) (hk:k ≤ N)
    (P:Finset (ℤ×ℤ)):
    rwBranchCount S N P j ≤ rwBranchCount S N P k:=by
  unfold rwBranchCount
  rw [←rwBranchNodes_nested hS hjk hk]
  exact Finset.card_image_le

theorem rwBranch_parent_fiber_capacity {S:ℕ}(hS:0 < S) (P:Finset (ℤ×ℤ)) (q:ℤ×ℤ):
    (P.filter (fun p=>rwParent S p=q)).card ≤ S^2:=by
  let A:Finset ℤ:=Finset.Ico (q.1*(S:ℤ)) ((q.1+1)*(S:ℤ))
  let B:Finset ℤ:=Finset.Ico (q.2*(S:ℤ)) ((q.2+1)*(S:ℤ))
  have hSub:P.filter (fun p=>rwParent S p=q)⊆A×ˢB:=by
    intro p hp
    have hEq:rwParent S p=q:=(Finset.mem_filter.mp hp).2
    have hX:p.1/(S:ℤ)=q.1:=congrArg Prod.fst hEq
    have hY:p.2/(S:ℤ)=q.2:=congrArg Prod.snd hEq
    have hS':(0:ℤ) < S:=by exact_mod_cast hS
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨(Int.le_ediv_iff_mul_le hS').mp hX.ge,
      (Int.ediv_lt_iff_lt_mul hS').mp (by omega)⟩,Finset.mem_Ico.mpr ⟨
      (Int.le_ediv_iff_mul_le hS').mp hY.ge,(Int.ediv_lt_iff_lt_mul hS').mp (by omega)⟩⟩
  have hC (a:ℤ):(Finset.Ico (a*(S:ℤ)) ((a+1)*(S:ℤ))).card=S:=by
    rw [Int.card_Ico,show (a+1)*(S:ℤ)-a*(S:ℤ)=S by ring,Int.toNat_natCast]
  exact (Finset.card_le_card hSub).trans_eq (by rw [Finset.card_product,hC,hC,pow_two])

theorem rwBranchCount_step {S N j:ℕ}(hS:0 < S) (hj:j < N) (P:Finset (ℤ×ℤ)):
    rwBranchCount S N P (j+1) ≤ S^2*rwBranchCount S N P j:=by
  have hIm:(rwBranchNodes S N P (j+1)).image (rwParent S)=rwBranchNodes S N P j:=by
    simpa only [Nat.add_sub_cancel_left,pow_one] using
      rwBranchNodes_nested hS (show j ≤ j+1 by omega) (show j+1 ≤ N by omega) P
  unfold rwBranchCount
  rw [Finset.card_eq_sum_card_image (rwParent S) (rwBranchNodes S N P (j+1)),hIm]
  exact (Finset.sum_le_sum (fun q hq=>rwBranch_parent_fiber_capacity hS _ q)).trans_eq (by simp [mul_comm])

theorem rwBranchNodes_root {S N:ℕ}(hS:0 < S){P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hBox:∀p∈P,0 ≤ p.1∧p.1 < (S^N:ℕ)∧0 ≤ p.2∧p.2 < (S^N:ℕ)):
    rwBranchNodes S N P 0={(0,0)}:=by
  have H:∀p∈P,rwParent (S^N) p=(0,0):=by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩:=hBox p hp
    apply Prod.ext
    · exact Int.ediv_eq_zero_of_lt h1 (by exact_mod_cast h2)
    · exact Int.ediv_eq_zero_of_lt h3 (by exact_mod_cast h4)
  unfold rwBranchNodes
  simp only [Nat.sub_zero]
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    simp [H q hq]
  · intro hp
    obtain ⟨q,hq⟩:=hP
    exact Finset.mem_image.mpr ⟨q,hq,(H q hq).trans (Finset.mem_singleton.mp hp).symm⟩

/-- Exact regular leaf multiplicities imply each true intermediate image
fiber has the global ratio of the numbers of occupied parent squares. -/
theorem rwBranchNode_fiber_ratio {S N j k:ℕ}(hS:0 < S) (hjk:j ≤ k) (hk:k ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r≤N,rwUniformAt P (S^(N-r)))
    {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P j):
    (((rwBranchNodes S N P k).filter (fun p=>rwParent (S^(k-j)) p=q)).card:ℝ)=
      (rwBranchCount S N P k:ℝ)/(rwBranchCount S N P j:ℝ):=by
  let W:=S^(N-k)
  let V:=S^(k-j)
  let U:=S^(N-j)
  have hW:0 < W:=by dsimp[W];positivity
  have hV:0 < V:=by dsimp[V];positivity
  have hWV:W*V=U:=by dsimp[W,V,U];rw [←pow_add];congr;omega
  obtain ⟨a,ha,hA⟩:=hU k hk
  obtain ⟨b,hb,hB⟩:=hU j (hjk.trans hk)
  let C:=(rwBranchNodes S N P k).filter (fun p=>rwParent V p=q)
  let Q:=P.filter (fun p=>rwParent U p=q)
  have hCsub:C⊆P.image (rwParent W):=Finset.filter_subset _ _
  have hQeq:Q=P.filter (fun p=>rwParent W p∈C):=by
    ext p
    simp only [Q,C,Finset.mem_filter,rwBranchNodes]
    change (p∈P∧rwParent U p=q)↔p∈P∧rwParent W p∈P.image (rwParent W)∧rwParent V (rwParent W p)=q
    rw [rwParent_compose hW hV,hWV]
    exact ⟨fun h=>⟨h.1,Finset.mem_image_of_mem _ h.1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  have hQcard:Q.card=C.card*a:=by
    rw [hQeq]
    exact ww_fiber_pullback_card P (rwParent W) hCsub (fun p hp=>hA p (hCsub hp))
  have hQc:Q.card=b:=hB q hq
  have hCardK:P.card=rwBranchCount S N P k*a:=by
    unfold rwBranchCount rwBranchNodes
    rw [Finset.card_eq_sum_card_image (rwParent W) P]
    exact Finset.sum_const_nat hA
  have hCardJ:P.card=rwBranchCount S N P j*b:=by
    unfold rwBranchCount rwBranchNodes
    rw [Finset.card_eq_sum_card_image (rwParent U) P]
    exact Finset.sum_const_nat hB
  have hN:rwBranchCount S N P k=rwBranchCount S N P j*C.card:=by
    rw [hQcard] at hQc
    rw [←hQc,hCardK] at hCardJ
    exact Nat.eq_of_mul_eq_mul_right ha (hCardJ.trans (by ring))
  change (C.card:ℝ)=_
  apply (eq_div_iff (show (rwBranchCount S N P j:ℝ)≠0 by exact_mod_cast (rwBranchCount_pos hP j).ne')).2
  exact_mod_cast (by rw [hN];ring : C.card*rwBranchCount S N P j=rwBranchCount S N P k)

end
end R532
