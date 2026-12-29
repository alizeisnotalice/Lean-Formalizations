module
public import R532.ActualCFJLZBetaTreeGeometry

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem BetaFrequencyTree.block_child_partition (T:BetaFrequencyTree)(r k a:ℕ):
    a∈T.block (r+1) k ↔ ∃j∈Finset.range T.branching,a∈T.block r (T.child k j):=by
  constructor
  · intro ha
    have hP:0<T.branching^r:=pow_pos (show 0<T.branching from by have:=T.branching_ge; omega) _
    change k*T.branching^(r+1)≤a ∧ a<(k+1)*T.branching^(r+1) at ha
    rw [pow_succ] at ha
    have hlo:T.branching*k≤a/(T.branching^r):=(Nat.le_div_iff_mul_le hP).2 (by nlinarith only [ha.1])
    have hhi:a/(T.branching^r)<T.branching*(k+1):=(Nat.div_lt_iff_lt_mul hP).2 (by nlinarith only [ha.2])
    refine ⟨a/(T.branching^r)-T.branching*k,Finset.mem_range.mpr (by rw [Nat.mul_add,Nat.mul_one] at hhi; omega),?_⟩
    change (T.branching*k+(a/T.branching^r-T.branching*k))*T.branching^r ≤ a ∧
      ((T.branching*k+(a/T.branching^r-T.branching*k))+1)*T.branching^r>a
    rw [Nat.add_sub_of_le hlo]
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hP).1 (Nat.lt_succ_self _)⟩
  · rintro ⟨j,hj,ha⟩
    exact T.block_child_subset r k j (Finset.mem_range.mp hj) ha

theorem BetaFrequencyTree.block_child_unique (T:BetaFrequencyTree)(r k a i j:ℕ)
    (hi:a∈T.block r (T.child k i))(hj:a∈T.block r (T.child k j)):i=j:=by
  have hP:0<T.branching^r:=pow_pos (show 0<T.branching from by have:=T.branching_ge; omega) _
  have hq (m:ℕ)(hm:a∈T.block r (T.child k m)):a/(T.branching^r)=T.child k m:=by
    have hlo: T.child k m ≤ a / T.branching^r := (Nat.le_div_iff_mul_le hP).2 hm.1
    have hhi:a / T.branching^r < T.child k m + 1 := (Nat.div_lt_iff_lt_mul hP).2 hm.2
    omega
  have aeq: T.child k i=T.child k j := (hq i hi).symm.trans (hq j hj)
  simpa only [BetaFrequencyTree.child,Nat.add_left_cancel_iff] using aeq

def treeDesc {ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):Finset ι:=
    S.filter (fun i=>leaf i∈T.block r k)

theorem treeDesc_subset {ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(r k j:ℕ)(hj:j<T.branching):
    treeDesc T S leaf r (T.child k j) ⊆ treeDesc T S leaf (r+1) k := by
  intro i hi
  simp only [treeDesc,Finset.mem_filter] at *
  exact ⟨hi.1,T.block_child_subset r k j hj hi.2⟩

theorem treeDesc_partition {ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):
    (Finset.range T.branching).biUnion (fun j=>treeDesc T S leaf r (T.child k j))=
      treeDesc T S leaf (r+1) k:=by
  ext i
  simp only [Finset.mem_biUnion,treeDesc,Finset.mem_filter,T.block_child_partition]
  aesop

theorem treeDesc_pairwise_disjoint {ι:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):
    (↑(Finset.range T.branching):Set ℕ).PairwiseDisjoint (fun j=>treeDesc T S leaf r (T.child k j)):=by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  apply hij
  exact T.block_child_unique r k (leaf a) i j (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem treeDesc_sum {ι:Type*}{α:Type*}[AddCommMonoid α](T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ)(f:ι→α):
    ∑j∈Finset.range T.branching,∑i∈treeDesc T S leaf r (T.child k j),f i=
      ∑i∈treeDesc T S leaf (r+1) k,f i:=by
  rw [←treeDesc_partition T S leaf r k,Finset.sum_biUnion]
  exact treeDesc_pairwise_disjoint T S leaf r k

end
end R532.CFJLZSelection
