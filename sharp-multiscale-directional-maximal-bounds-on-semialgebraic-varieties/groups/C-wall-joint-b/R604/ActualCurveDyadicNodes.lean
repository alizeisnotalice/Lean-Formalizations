module
public import R604.ActualCurveLocalMaxBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

def curveLevelNodes (N k:ℕ):Finset ℕ:=(Finset.range N).filter (fun q=>q*2^k<N)

def curveNodeIndex (k i:ℕ):ℕ:=i/2^k

def curveNodeFirst (k q:ℕ):ℕ:=q*2^k

def curveNodeLast (N k q:ℕ):ℕ:=min (N-1) ((q+1)*2^k-1)

theorem curveNode_mem {N k i:ℕ} (hi:i<N):curveNodeIndex k i∈curveLevelNodes N k:=by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr ((Nat.div_le_self i (2^k)).trans_lt hi),
    (Nat.div_mul_le_self i (2^k)).trans_lt hi⟩

theorem curveNode_bounds {N k q:ℕ} (hq:q∈curveLevelNodes N k):
    curveNodeFirst k q≤curveNodeLast N k q∧curveNodeLast N k q<N:=by
  have h:=Finset.mem_filter.mp hq
  have hPow:0<(2:ℕ)^k:=by positivity
  have hL:q*2^k < (q+1)*2^k:=Nat.mul_lt_mul_of_pos_right (by omega) hPow
  unfold curveNodeFirst curveNodeLast
  constructor
  · exact le_min (by omega) (by omega)
  · exact (min_le_left _ _).trans_lt (by omega)

theorem curveNode_contains {N k i:ℕ} (hi:i<N):
    curveNodeFirst k (curveNodeIndex k i)≤ i ∧ i ≤ curveNodeLast N k (curveNodeIndex k i):=by
  constructor
  · exact Nat.div_mul_le_self i _
  · unfold curveNodeLast curveNodeIndex
    have h:=Nat.lt_mul_div_succ i (show 0<(2:ℕ)^k by positivity)
    rw [Nat.mul_comm] at h
    exact le_min (by omega) (by omega)

theorem curveNodeIndex_parent (k i:ℕ):
    curveNodeIndex (k+1) i=curveNodeIndex k i/2:=by
  simp [curveNodeIndex,pow_succ,Nat.div_div_eq_div_mul]

theorem curveNode_parent_mem {N k q:ℕ} (hq:q∈curveLevelNodes N k):
    q/2∈curveLevelNodes N (k+1):=by
  have h:=Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_le_self q 2).trans_lt (Finset.mem_range.mp h.1)),?_⟩
  rw [pow_succ,Nat.mul_comm (2^k),←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self q 2)).trans_lt h.2

theorem curveNode_parent_bounds (N k q:ℕ):
    curveNodeFirst (k+1) (q/2)≤curveNodeFirst k q ∧
    curveNodeLast N k q≤curveNodeLast N (k+1) (q/2):=by
  unfold curveNodeFirst curveNodeLast
  rw [pow_succ,Nat.mul_comm (2^k)]
  constructor
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self q 2)
  · apply min_le_min le_rfl
    have h:q+1≤(q/2+1)*2:=by omega
    rw [←Nat.mul_assoc]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _

theorem curveNode_disjoint_indices {N k q p:ℕ} (h:q<p):
    curveNodeLast N k q<curveNodeFirst k p:=by
  have hP:0<(2:ℕ)^k:=by positivity
  unfold curveNodeLast curveNodeFirst
  have H:(q+1)*2^k≤p*2^k:=Nat.mul_le_mul_right _ (by omega)
  have Hp:0<(q+1)*2^k:=by positivity
  exact (min_le_right _ _).trans_lt (by omega)

theorem curveNode_root_index (N h:ℕ) (hN:N≤2^h) (i:Fin N):curveNodeIndex h i.val=0:=
  Nat.div_eq_of_lt (i.isLt.trans_le hN)

theorem curveNode_root_unique {N h:ℕ} (hN:N≤2^h) (q:ℕ) (hq:q∈curveLevelNodes N h):q=0:=by
  by_contra! hc
  have H:2^h≤q*2^h:=by simpa using Nat.mul_le_mul_right (2^h) (Nat.one_le_iff_ne_zero.mpr hc)
  exact (not_lt_of_ge (hN.trans H)) (Finset.mem_filter.mp hq).2

theorem curveNode_leaf_bounds {N q:ℕ} (hq:q∈curveLevelNodes N 0):
    curveNodeFirst 0 q=q ∧ curveNodeLast N 0 q=q:=by
  have H:=Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  simp [curveNodeFirst,curveNodeLast,show min (N-1) q=q from min_eq_right (by omega)]

theorem curveNode_parent_sum_le {N k:ℕ} (F:ℕ→ℝ) (hF:∀i,0≤F i):
    ∑q∈curveLevelNodes N k,F (q/2)≤2*∑p∈curveLevelNodes N (k+1),F p:=by
  have H:∀q∈curveLevelNodes N k,q/2∈curveLevelNodes N (k+1):=fun _ h=>curveNode_parent_mem h
  rw [←Finset.sum_fiberwise_of_maps_to H]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hc:((curveLevelNodes N k).filter (fun q=>q/2=p)).card≤2:=by
    apply (Finset.card_le_card (t:={2*p,2*p+1}) ?_).trans Finset.card_le_two
    intro q hq
    have h: q/2=p:=(Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have he:∀q∈(curveLevelNodes N k).filter (fun q=>q/2=p),F (q/2)=F p:=fun q hq=>congrArg F (Finset.mem_filter.mp hq).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hF p)

end
end R604
