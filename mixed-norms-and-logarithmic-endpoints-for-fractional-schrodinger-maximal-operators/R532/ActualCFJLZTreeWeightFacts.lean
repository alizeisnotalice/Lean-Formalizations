module
public import R532.ActualCFJLZTreeMass

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem treeMassWeight_zero_inactive {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hΛ:0≤Λ):∀r k,treeDesc T S leaf r k=∅→∀z,treeMass T S leaf p w Λ r k z=0 ∧ treeWeight T S leaf p w Λ r k z=0:=by
  intro r
  induction r with
  |zero=>
    intro k h z
    have hm:treeMass T S leaf p w Λ 0 k z=0:=by simp [treeMass,h]
    exact ⟨hm,by rw [treeWeight_eq_min,hm,min_eq_left (treeCap_nonneg T hΛ _)]⟩
  |succ r ih=>
    intro k h z
    have hz:∀j∈Finset.range T.branching,treeWeight T S leaf p w Λ r (T.child k j) z=0:=by
      intro j hj
      have hs:=treeDesc_subset T S leaf r k j (Finset.mem_range.mp hj)
      rw [h,Finset.subset_empty] at hs
      exact (ih _ hs z).2
    have hm:treeMass T S leaf p w Λ (r+1) k z=0:=Finset.sum_eq_zero hz
    exact ⟨hm,by rw [treeWeight_eq_min,hm,min_eq_left (treeCap_nonneg T hΛ _)]⟩

theorem treeMassWeight_pos_active {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hΛ:0<Λ)(hp:∀i∈S,0<p i)(hw:∀i∈S,∀z,0<w i z):
    ∀r k,(treeDesc T S leaf r k).Nonempty→∀z,0<treeMass T S leaf p w Λ r k z ∧ 0<treeWeight T S leaf p w Λ r k z:=by
  intro r
  induction r with
  |zero=>
    intro k h z
    have hm:0<treeMass T S leaf p w Λ 0 k z:=by
      unfold treeMass
      exact Finset.sum_pos (fun i hi=>mul_pos (hp i (Finset.mem_filter.mp hi).1)
        (hw i (Finset.mem_filter.mp hi).1 z)) h
    exact ⟨hm,by rw [treeWeight_eq_min]; exact lt_min hm (treeCap_pos T hΛ _)⟩
  |succ r ih=>
    intro k h z
    rw [←treeDesc_partition T S leaf r k,Finset.biUnion_nonempty] at h
    obtain ⟨j,hj,hact⟩:=h
    have hm:0<treeMass T S leaf p w Λ (r+1) k z:=by
      unfold treeMass
      apply Finset.sum_pos'
      · intro l hl
        by_cases h:(treeDesc T S leaf r (T.child k l)).Nonempty
        · exact (ih _ h z).2.le
        · rw [(treeMassWeight_zero_inactive T S leaf p w Λ hΛ.le r _ (Finset.not_nonempty_iff_eq_empty.mp h) z).2]
      · exact ⟨j,hj,(ih _ hact z).2⟩
    exact ⟨hm,by rw [treeWeight_eq_min]; exact lt_min hm (treeCap_pos T hΛ _)⟩

theorem treeMassWeight_comparable {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hΛ:0≤Λ)(hp:∀i∈S,0≤p i){C v A H:ℝ}{N:ℕ}(hC:0≤C)(hA:0<A)(hH:0<H):
    ∀r k,(∀i∈treeDesc T S leaf r k,weightComparable (w i) C v A H N) →
      weightComparable (treeMass T S leaf p w Λ r k) C v A H N ∧
      weightComparable (treeWeight T S leaf p w Λ r k) C v A H N:=by
  intro r
  induction r with
  |zero=>
    intro k hw
    have hm:weightComparable (treeMass T S leaf p w Λ 0 k) C v A H N:=
      comparable_sum _ w p (fun i hi=>hp i (Finset.mem_filter.mp hi).1) hw
    refine ⟨hm,?_⟩
    exact comparable_cap hC hA hH hm (treeCap_nonneg T hΛ _)
  |succ r ih=>
    intro k hw
    have hm:weightComparable (treeMass T S leaf p w Λ (r+1) k) C v A H N:=by
      change weightComparable (fun z=>∑j∈Finset.range T.branching,treeWeight T S leaf p w Λ r (T.child k j) z) C v A H N
      simpa only [one_mul] using
        (comparable_sum (Finset.range T.branching) (fun j=>treeWeight T S leaf p w Λ r (T.child k j)) (fun _=>1)
          (fun j hj=>zero_le_one) (fun j hj=>(ih _ (fun i hi=>hw i (treeDesc_subset T S leaf r k j (Finset.mem_range.mp hj) hi))).2))
    exact ⟨hm,comparable_cap hC hA hH hm (treeCap_nonneg T hΛ _)⟩

/-- Exact active children; empty descendant blocks have zero weight and
will be omitted from reciprocal-weight estimates. -/
def treeActiveChildren {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ):Finset ℕ:=
    (Finset.range T.branching).filter (fun j=>(treeDesc T S leaf r (T.child k j)).Nonempty)

theorem treeActiveChildren_nonempty {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(r k:ℕ)
    (h:(treeDesc T S leaf (r+1) k).Nonempty):(treeActiveChildren T S leaf r k).Nonempty:=by
  rw [←treeDesc_partition T S leaf r k,Finset.biUnion_nonempty] at h
  obtain ⟨j,hj,hact⟩:=h
  exact ⟨j,Finset.mem_filter.mpr ⟨hj,hact⟩⟩

theorem treeMass_active_sum {ι:Type*}(T:CFJLZTree)(S:Finset ι)(leaf:ι→ℕ)(p:ι→ℝ)(w:ι→Plane→ℝ)(Λ:ℝ)
    (hΛ:0≤Λ)(r k:ℕ)(z:Plane):
    treeMass T S leaf p w Λ (r+1) k z=
      ∑j∈treeActiveChildren T S leaf r k,treeWeight T S leaf p w Λ r (T.child k j) z:=by
  unfold treeMass treeActiveChildren
  symm
  apply Finset.sum_filter_of_ne
  intro j hj h
  by_contra hn
  exact h (treeMassWeight_zero_inactive T S leaf p w Λ hΛ r _ (Finset.not_nonempty_iff_eq_empty.mp hn) z).2

end
end R532.Decoupling
