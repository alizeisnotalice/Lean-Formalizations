module
public import R532.ActualCFJLZAncestorCounts

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem BetaFrequencyTree.block_of_quotient (T:BetaFrequencyTree)(r i:ℕ):
    i∈T.block r (i/T.branching^r):=by
  have hp:0<T.branching^r:=pow_pos (by have:=T.branching_ge;omega) _
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩

theorem BetaFrequencyTree.leaf_ancestor (T:BetaFrequencyTree){I:FrequencyNode}(i q:ℕ)
    (hi:i∈T.block I.1 I.2)(hq:I.1≤q):
    T.ancestor I (q,i/T.branching^q):=by
  refine ⟨hq,?_⟩
  have he:q=I.1+(q-I.1):=by omega
  conv_rhs=>rw [he,pow_add,←Nat.div_div_eq_div_mul,T.block_quotient _ _ _ hi]

theorem betaPathMass_uncapped_succ {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X)(r:ℕ)
    (hUncap:betaTreeMass T S leaf e β Λ (r+1) (leaf i/T.branching^(r+1)) z≤betaTreeCap T β Λ (r+1)):
    betaPathMass T S leaf e β Λ (r+1) i z=betaPathMass T S leaf e β Λ r i z:=by
  let k:=leaf i/T.branching^(r+1)
  have hw:betaTreeWeight T S leaf e β Λ (r+1) k z=betaTreeMass T S leaf e β Λ (r+1) k z:=by
    rw [betaTreeWeight_min,min_eq_left hUncap]
  have hsum:∑j∈treeDesc T S leaf (r+1) k,betaPathMass T S leaf e β Λ r j z=
      betaTreeMass T S leaf e β Λ (r+1) k z:=by
    rw [←treeDesc_sum T S leaf r k (fun j=>betaPathMass T S leaf e β Λ r j z),betaTreeMass]
    exact Finset.sum_congr rfl (fun j _=>betaPathMass_sum T S leaf e β Λ hΛ he _ _ _)
  have hm:i∈treeDesc T S leaf (r+1) k:=Finset.mem_filter.mpr ⟨hi,T.block_of_quotient _ _⟩
  have hle:betaPathMass T S leaf e β Λ r i z≤betaTreeMass T S leaf e β Λ (r+1) k z:=by
    rw [←hsum]
    exact Finset.single_le_sum (fun j hj=>(betaPathMass_nonneg_le T S leaf e β Λ hΛ he j (Finset.mem_filter.mp hj).1 z r).1) hm
  change betaTreeRatio T S leaf e β Λ (r+1) k z * _ = _
  unfold betaTreeRatio
  rw [hw]
  by_cases hzero:betaTreeMass T S leaf e β Λ (r+1) k z=0
  · have hp:betaPathMass T S leaf e β Λ r i z=0:=le_antisymm (hle.trans_eq hzero)
      (betaPathMass_nonneg_le T S leaf e β Λ hΛ he i hi z r).1
    simp [hzero,hp]
  · rw [div_self hzero,one_mul]

theorem betaPathMass_uncapped_zero {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X)
    (hUncap:betaTreeMass T S leaf e β Λ 0 (leaf i) z≤betaTreeCap T β Λ 0):
    betaPathMass T S leaf e β Λ 0 i z=e i z:=by
  have hm:i∈treeDesc T S leaf 0 (leaf i):=Finset.mem_filter.mpr ⟨hi,by simp [BetaFrequencyTree.block]⟩
  have hle:e i z≤betaTreeMass T S leaf e β Λ 0 (leaf i) z:=by
    rw [betaTreeMass]
    exact Finset.single_le_sum (fun j hj=>he j (Finset.mem_filter.mp hj).1 z) hm
  rw [betaPathMass,betaTreeRatio,betaTreeWeight_min,min_eq_left hUncap]
  by_cases hzero:betaTreeMass T S leaf e β Λ 0 (leaf i) z=0
  · have hp:e i z=0:=le_antisymm (hle.trans_eq hzero) (he i hi z)
    simp [hp]
  · rw [div_self hzero,one_mul]

theorem betaPathMass_uncapped_range {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι→ℕ)
    (e:ι→X→ℝ)(β Λ:ℝ)(hΛ:0≤Λ)(he:∀i∈S,∀z,0≤e i z)
    (i:ι)(hi:i∈S)(z:X){r q:ℕ}(hrq:r≤q)
    (hUncap:∀s,r<s→s≤q→betaTreeMass T S leaf e β Λ s (leaf i/T.branching^s) z≤betaTreeCap T β Λ s):
    betaPathMass T S leaf e β Λ q i z=betaPathMass T S leaf e β Λ r i z:=by
  induction q,hrq using Nat.le_induction with
  |base=>rfl
  |succ q hr ih=>
    rw [betaPathMass_uncapped_succ T S leaf e β Λ hΛ he i hi z q (hUncap _ (by omega) le_rfl)]
    exact ih (fun s hs hs'=>hUncap s hs (hs'.trans (Nat.le_succ _)))

end R532.CFJLZSelection
