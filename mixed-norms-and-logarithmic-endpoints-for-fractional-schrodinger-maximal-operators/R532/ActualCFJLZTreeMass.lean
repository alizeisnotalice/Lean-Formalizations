module
public import R532.ActualCFJLZTreeGeometry

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem CFJLZTree.block_child_partition (T:CFJLZTree)(r k a:ℕ):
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

theorem CFJLZTree.block_child_unique (T:CFJLZTree)(r k a i j:ℕ)
    (hi:a∈T.block r (T.child k i))(hj:a∈T.block r (T.child k j)):i=j:=by
  have hP:0<T.branching^r:=pow_pos (show 0<T.branching from by have:=T.branching_ge; omega) _
  have hq (m:ℕ)(hm:a∈T.block r (T.child k m)):a/(T.branching^r)=T.child k m:=by
    have hlo: T.child k m ≤ a / T.branching^r := (Nat.le_div_iff_mul_le hP).2 hm.1
    have hhi:a / T.branching^r < T.child k m + 1 := (Nat.div_lt_iff_lt_mul hP).2 hm.2
    omega
  have aeq: T.child k i=T.child k j := (hq i hi).symm.trans (hq j hj)
  simpa only [CFJLZTree.child,Nat.add_left_cancel_iff] using aeq

def treeDesc {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):Finset ι:=
    S.filter (fun i=>leaf i∈T.block r k)

theorem treeDesc_subset {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k j:ℕ)(hj:j<T.branching):
    treeDesc T S leaf r (T.child k j) ⊆ treeDesc T S leaf (r+1) k := by
  intro i hi
  simp only [treeDesc,Finset.mem_filter] at *
  exact ⟨hi.1,T.block_child_subset r k j hj hi.2⟩

theorem treeDesc_partition {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):
    (Finset.range T.branching).biUnion (fun j=>treeDesc T S leaf r (T.child k j))=
      treeDesc T S leaf (r+1) k:=by
  ext i
  simp only [Finset.mem_biUnion,treeDesc,Finset.mem_filter,T.block_child_partition]
  aesop

theorem treeDesc_pairwise_disjoint {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):
    (↑(Finset.range T.branching):Set ℕ).PairwiseDisjoint (fun j=>treeDesc T S leaf r (T.child k j)):=by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  apply hij
  exact T.block_child_unique r k (leaf a) i j (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem treeDesc_sum {ι:Type*}{α:Type*}[AddCommMonoid α](T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ)(f:ι→α):
    ∑j∈Finset.range T.branching,∑i∈treeDesc T S leaf r (T.child k j),f i=
      ∑i∈treeDesc T S leaf (r+1) k,f i:=by
  rw [←treeDesc_partition T S leaf r k,Finset.sum_biUnion]
  exact treeDesc_pairwise_disjoint T S leaf r k

def treeCap (T:CFJLZTree)(Λ:ℝ)(r:ℕ):ℝ:=Λ*(T.scale r)^(-1/2:ℝ)

def treeWeight {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ):
    ℕ→ℕ→Plane→ℝ
  | 0, k, z =>min (∑i∈treeDesc T S leaf 0 k,p i*w i z) (treeCap T Λ 0)
  | r+1, k, z =>min (∑j∈Finset.range T.branching,treeWeight T S leaf p w Λ r (T.child k j) z) (treeCap T Λ (r+1))

def treeMass {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ):
    ℕ→ℕ→Plane→ℝ
  | 0, k, z =>∑i∈treeDesc T S leaf 0 k,p i*w i z
  | r+1, k, z =>∑j∈Finset.range T.branching,treeWeight T S leaf p w Λ r (T.child k j) z

theorem treeCap_nonneg (T:CFJLZTree){Λ:ℝ}(hΛ:0≤Λ)(r:ℕ):0≤treeCap T Λ r:=mul_nonneg hΛ (Real.rpow_nonneg (T.scale_pos r).le _)

theorem treeCap_pos (T:CFJLZTree){Λ:ℝ}(hΛ:0<Λ)(r:ℕ):0<treeCap T Λ r:=mul_pos hΛ (Real.rpow_pos_of_pos (T.scale_pos r) _)

theorem treeWeight_eq_min {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)(r k:ℕ)(z:Plane):
    treeWeight T S leaf p w Λ r k z=min (treeMass T S leaf p w Λ r k z) (treeCap T Λ r):=by
  cases r <;> rfl

theorem treeMassWeight_bounds {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hΛ:0≤Λ)(hp:∀i∈S,0≤p i)(hw:∀i∈S,∀z,0≤w i z ∧ w i z≤1):
    ∀r k z,0≤treeWeight T S leaf p w Λ r k z ∧
      treeWeight T S leaf p w Λ r k z≤treeMass T S leaf p w Λ r k z ∧
      treeMass T S leaf p w Λ r k z≤∑i∈treeDesc T S leaf r k,p i:=by
  intro r
  induction r with
  |zero=>
    intro k z
    rw [treeWeight_eq_min]
    simp only [treeMass]
    refine ⟨le_min (Finset.sum_nonneg (fun i hi=>mul_nonneg (hp i (Finset.mem_filter.mp hi).1)
      (hw i (Finset.mem_filter.mp hi).1 z).1)) (treeCap_nonneg T hΛ _),min_le_left _ _,?_⟩
    exact Finset.sum_le_sum (fun i hi=>mul_le_of_le_one_right (hp i (Finset.mem_filter.mp hi).1) (hw i (Finset.mem_filter.mp hi).1 z).2)
  |succ r ih=>
    intro k z
    rw [treeWeight_eq_min]
    simp only [treeMass]
    refine ⟨le_min (Finset.sum_nonneg (fun j hj=>(ih _ z).1)) (treeCap_nonneg T hΛ _),min_le_left _ _,?_⟩
    rw [←treeDesc_sum T S leaf r k p]
    exact Finset.sum_le_sum (fun j hj=>(ih _ z).2.1.trans (ih _ z).2.2)

theorem treeMassWeight_measurable {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hw:∀i∈S,Measurable (w i)):∀r k,Measurable (treeMass T S leaf p w Λ r k) ∧ Measurable (treeWeight T S leaf p w Λ r k):=by
  intro r
  induction r with
  |zero=>
    intro k
    have hm:Measurable (treeMass T S leaf p w Λ 0 k):=by
      unfold treeMass
      exact Finset.measurable_fun_sum (treeDesc T S leaf 0 k) (fun i hi=>measurable_const.mul (hw i (Finset.mem_filter.mp hi).1))
    refine ⟨hm,?_⟩
    convert hm.min (measurable_const (a:=treeCap T Λ 0)) using 1
    funext z; exact treeWeight_eq_min _ _ _ _ _ _ _ _ z
  |succ r ih=>
    intro k
    have hm:Measurable (treeMass T S leaf p w Λ (r+1) k):=by
      unfold treeMass
      exact Finset.measurable_fun_sum (Finset.range T.branching) (fun j hj=>(ih _).2)
    refine ⟨hm,?_⟩
    convert hm.min (measurable_const (a:=treeCap T Λ (r+1))) using 1
    funext z; exact treeWeight_eq_min _ _ _ _ _ _ _ _ z

end
end R532.Decoupling
