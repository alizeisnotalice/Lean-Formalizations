module
public import R532.ActualCFJLZTreeLeaf

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2200000

theorem sum_range_blocks {α:Type*}[AddCommMonoid α](B m:ℕ)(f:ℕ→α):
    ∑k∈Finset.range m,∑j∈Finset.range B,f (B*k+j)=∑j∈Finset.range (m*B),f j:=by
  induction m with
  |zero=>simp
  |succ m ih=>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]
    rw [Nat.mul_comm B m]

def treeLevelEnergy {ι:Type*}(D:CFJLZTreeData ι)(r:ℕ):ℝ≥0∞:=
    ∑k∈Finset.range (D.T.nodeCount r),D.energy r k

theorem treeLevelEnergy_step {ι:Type*}(D:CFJLZTreeData ι){r:ℕ}(hr:r+1≤D.T.depth)(A:ℝ≥0∞)
    (h:∀k<D.T.nodeCount (r+1),D.energy (r+1) k≤A*∑j∈Finset.range D.T.branching,D.energy r (D.T.child k j)):
    treeLevelEnergy D (r+1)≤A*treeLevelEnergy D r:=by
  unfold treeLevelEnergy
  calc
    _ ≤ ∑k∈Finset.range (D.T.nodeCount (r+1)),A*∑j∈Finset.range D.T.branching,D.energy r (D.T.child k j):=
      Finset.sum_le_sum fun k hk=>h k (Finset.mem_range.mp hk)
    _ = _:=by
      rw [←Finset.mul_sum,D.T.nodeCount_child hr]
      congr 1
      exact sum_range_blocks _ _ (D.energy r)

theorem CFJLZTree.block_zero_mem (T:CFJLZTree)(k a:ℕ):a∈T.block 0 k↔a=k:=by
  change (k*T.branching^0≤a ∧ a<(k+1)*T.branching^0)↔a=k
  simp only [pow_zero,mul_one]; omega

theorem treeDesc_zero_partition {ι:Type*}(D:CFJLZTreeData ι)(h:∀i∈D.S,D.leaf i<D.T.nodeCount 0):
    (Finset.range (D.T.nodeCount 0)).biUnion (D.active 0)=D.S:=by
  ext i
  simp only [Finset.mem_biUnion,CFJLZTreeData.active,treeDesc,Finset.mem_filter,D.T.block_zero_mem,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,hi,_⟩; exact hi
  · intro hi; exact ⟨D.leaf i,h i hi,hi,rfl⟩

theorem treeDesc_zero_pairwise_disjoint {ι:Type*}(D:CFJLZTreeData ι):
    (↑(Finset.range (D.T.nodeCount 0)):Set ℕ).PairwiseDisjoint (D.active 0):=by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h₁: D.leaf i=a:=(D.T.block_zero_mem _ _).1 (Finset.mem_filter.mp hi).2
  have h₂: D.leaf i=b:=(D.T.block_zero_mem _ _).1 (Finset.mem_filter.mp hj).2
  exact hab (h₁.symm.trans h₂)

theorem treeLevelEnergy_leaf {ι:Type*}(D:CFJLZTreeData ι){B:ℝ}(hB:0≤B)
    (hp:∀i∈D.S,0≤D.p i)(hidx:∀i∈D.S,D.leaf i<D.T.nodeCount 0)
    (h:∀k<D.T.nodeCount 0,D.energy 0 k≤ENNReal.ofReal (B*∑i∈D.active 0 k,D.p i)):
    treeLevelEnergy D 0≤ENNReal.ofReal (B*∑i∈D.S,D.p i):=by
  unfold treeLevelEnergy
  calc
    _ ≤ ∑k∈Finset.range (D.T.nodeCount 0),ENNReal.ofReal (B*∑i∈D.active 0 k,D.p i):=Finset.sum_le_sum fun k hk=>h k (Finset.mem_range.mp hk)
    _ = _:=by
      simp only [ENNReal.ofReal_mul hB]
      rw [←Finset.mul_sum]
      have hnn:∀k∈Finset.range (D.T.nodeCount 0),0≤∑i∈D.active 0 k,D.p i:=fun k hk=>Finset.sum_nonneg fun i hi=>hp i (Finset.mem_filter.mp hi).1
      rw [←ENNReal.ofReal_sum_of_nonneg hnn]
      rw [←Finset.sum_biUnion (treeDesc_zero_pairwise_disjoint D),treeDesc_zero_partition D hidx]

def exceptionalCount (d r:ℕ):ℕ:=min r 1 + (r-(d-2))

theorem exceptionalCount_zero (d:ℕ):exceptionalCount d 0=0:=by simp [exceptionalCount]

theorem exceptionalCount_mono (d r:ℕ):exceptionalCount d r≤exceptionalCount d (r+1):=by unfold exceptionalCount; omega

theorem exceptionalCount_step (d r:ℕ)(h:r=0 ∨ d≤r+2):exceptionalCount d r+1≤exceptionalCount d (r+1):=by
  unfold exceptionalCount
  omega

theorem exceptionalCount_le_three {d r:ℕ}(hr:r≤d):exceptionalCount d r≤3:=by unfold exceptionalCount; omega

theorem actual_tree_iteration {ι:Type*}(D:CFJLZTreeData ι){A Q B:ℝ≥0∞}(hA:1≤A)(hQ:1≤Q)
    (h₀:treeLevelEnergy D 0≤B)
    (hregular:∀r, r+1 ≤ D.T.depth → 0 < r → r+2 < D.T.depth → treeLevelEnergy D (r+1)≤A*treeLevelEnergy D r)
    (hany:∀r, r+1 ≤ D.T.depth → treeLevelEnergy D (r+1)≤Q*treeLevelEnergy D r):
    ∀r≤D.T.depth,treeLevelEnergy D r≤Q^(exceptionalCount D.T.depth r)*A^r*B:=by
  intro r
  induction r with
  |zero=>intro hr; simpa [exceptionalCount_zero] using h₀
  |succ r ih=>
    intro hr
    have hĥ:=ih (by omega)
    by_cases h:0<r∧r+2<D.T.depth
    · calc
        _ ≤ A*treeLevelEnergy D r:=hregular r hr h.1 h.2
        _ ≤ A*(Q^(exceptionalCount D.T.depth r)*A^r*B):=mul_le_mul_right hĥ _
        _ = Q^(exceptionalCount D.T.depth r)*A^(r+1)*B:=by rw [pow_succ]; ac_rfl
        _ ≤ _:=by
          exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_right hQ (exceptionalCount_mono D.T.depth r)) _) _
    · have he:exceptionalCount D.T.depth r+1≤exceptionalCount D.T.depth (r+1):=exceptionalCount_step _ _ (by omega)
      calc
        _ ≤ Q*treeLevelEnergy D r:=hany r hr
        _ ≤ Q*(Q^(exceptionalCount D.T.depth r)*A^r*B):=mul_le_mul_right hĥ _
        _ = Q^(exceptionalCount D.T.depth r+1)*A^r*B:=by rw [pow_succ]; ac_rfl
        _ ≤ _:=by
          exact mul_le_mul_left (mul_le_mul' (pow_le_pow_right hQ he) (pow_le_pow_right hA (Nat.le_succ _))) _

end
end R532.Decoupling
