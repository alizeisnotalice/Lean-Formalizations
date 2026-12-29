module
public import R532.ActualCFJLZWindowExistence

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact pointwise raw sum of all leaf descendants and the two possible
operations from the same tree: capping along a path, or retaining the
uncapped leaf sum. -/
def rawTree {α:Type*}[AddCommMonoid α](T:CFJLZTree)(F:ℕ→α):ℕ→ℕ→α
  | 0,k=>F k
  | r+1,k=>∑j∈Finset.range T.branching,rawTree T F r (T.child k j)

def cutoffTree (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ):ℕ→ℕ→ℂ
  | 0,k=>χ 0 k*F k
  | r+1,k=>χ (r+1) k*∑j∈Finset.range T.branching,cutoffTree T F χ r (T.child k j)

def descendantErr (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ):ℕ→ℕ→ℂ
  | 0,k=>(1-χ 0 k)*F k
  | r+1,k=>(1-χ (r+1) k)*rawTree T F (r+1) k+
      χ (r+1) k*∑j∈Finset.range T.branching,descendantErr T F χ r (T.child k j)

theorem actual_tree_telescoping (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ):
    ∀r k,rawTree T F r k=cutoffTree T F χ r k+descendantErr T F χ r k:=by
  intro r
  induction r with
  |zero=>intro k; simp [rawTree,cutoffTree,descendantErr]; ring
  |succ r ih=>
    intro k
    have hh:(∑j∈Finset.range T.branching,rawTree T F r (T.child k j))=
        (∑j∈Finset.range T.branching,cutoffTree T F χ r (T.child k j))+
        (∑j∈Finset.range T.branching,descendantErr T F χ r (T.child k j)):=by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j hj=>ih _)
    simp only [cutoffTree,descendantErr,rawTree]
    rw [hh]
    ring

/-- Above-node path with one factor per strict ancestor (the empty path
has unit product). The formula is exactly the original (2.27), expressed
recursively without possible ambiguity at the leaf or root endpoints. -/
def ancestorErr (a:ℂ):List ℂ→ℂ
  | []=>0
  | χ::xs=>(1-χ)*a+χ*ancestorErr a xs

theorem ancestor_telescoping (a:ℂ)(xs:List ℂ):a=xs.prod*a+ancestorErr a xs:=by
  induction xs with
  |nil=>simp [ancestorErr]
  |cons χ xs ih=>simp only [List.prod_cons,ancestorErr]; linear_combination χ*ih

theorem actual_full_telescoping (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ)(r k:ℕ)(xs:List ℂ):
    rawTree T F r k=xs.prod*cutoffTree T F χ r k+
      (xs.prod*descendantErr T F χ r k+ancestorErr (rawTree T F r k) xs):=by
  have hi:=actual_tree_telescoping T F χ r k
  have ha:=ancestor_telescoping (rawTree T F r k) xs
  linear_combination ha+xs.prod*hi

theorem list_norm_prod_le_one (xs:List ℂ)(h:∀x∈xs,‖x‖≤1):‖xs.prod‖≤1:=by
  induction xs with
  |nil=>simp
  |cons x xs ih=>
    rw [List.prod_cons,norm_mul]
    exact mul_le_one₀ (h x (by simp)) (norm_nonneg _) (ih (fun y hy=>h y (by simp [hy])))

theorem list_norm_prod_le_small (xs:List ℂ)(h:∀x∈xs,‖x‖≤1){δ:ℝ}
    (hx:∃x∈xs,‖x‖≤δ):‖xs.prod‖≤δ:=by
  induction xs with
  |nil=>simp at hx
  |cons x xs ih=>
    rw [List.prod_cons,norm_mul]
    obtain ⟨a,ha,ha'⟩:=hx
    rcases List.mem_cons.mp ha with rfl|ha
    · exact (mul_le_of_le_one_right (norm_nonneg _) (list_norm_prod_le_one xs (fun y hy=>h y (by simp [hy])))).trans ha'
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h x (by simp))).trans (ih (fun y hy=>h y (by simp [hy])) ⟨a,ha,ha'⟩)

/-- Coefficient bound for any nonselected interval in (2.27): either its
own cutoff is nearly one or some strict ancestor cutoff is tiny. -/
theorem discarded_coefficient_bound (x:ℂ)(xs:List ℂ){δ:ℝ}(h:∀a∈xs,‖a‖≤1)(hδ:0≤δ)
    (hx:‖1-x‖≤1)(hsmall:‖1-x‖≤δ ∨ ∃a∈xs,‖a‖≤δ):
    ‖(1-x)*xs.prod‖≤δ:=by
  rw [norm_mul]
  rcases hsmall with hs|hs
  · exact (mul_le_of_le_one_right (norm_nonneg _) (list_norm_prod_le_one xs h)).trans hs
  · exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (list_norm_prod_le_small xs h hs)

theorem infiniteTreeY_cutoffTree {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(z:Plane):
    ∀r k,infiniteTreeY D S r k z=
      cutoffTree D.T (fun k=>∑'i:ι,if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0)
        (fun r k=>infiniteTreeχ D S r k z) r k:=by
  intro r
  induction r with
  |zero=>intro k; rfl
  |succ r ih=>intro k; simp only [infiniteTreeY,cutoffTree,ih]

end
end R532.Decoupling
