module
public import R532.ActualABCProjectionRobust

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Indexed close pairs retain the true multiplicities even when projected
values coincide. -/
def abcCollision {ι : Type*} (S:Finset ι)(f:ι→ℤ) : Finset (ι×ι) :=
  (S×ˢS).filter fun p => f p.1=f p.2

theorem abc_collision_square {ι:Type*}(S:Finset ι)(f:ι→ℤ):
    (S.card:ℝ)^2 ≤ ((S.image f).card:ℝ)*(abcCollision S f).card := by
  let J := S.image f
  let N : ℤ→ℕ := fun j => (S.filter fun i=>f i=j).card
  have hCount : (S.card:ℝ)=∑j∈J,(N j:ℝ) := by
    rw [Finset.card_eq_sum_card_image f S,Nat.cast_sum]
  have hCS : (S.card:ℝ)^2≤(J.card:ℝ)*∑j∈J,(N j:ℝ)^2 := by
    rw [hCount]; exact sq_sum_le_card_mul_sum_sq
  let G : ℤ→Finset (ι×ι) := fun j => (S.filter fun i=>f i=j)×ˢ(S.filter fun i=>f i=j)
  have hUnion : J.biUnion G=abcCollision S f := by
    ext p; simp only [Finset.mem_biUnion,abcCollision,Finset.mem_filter,Finset.mem_product,G]
    constructor
    · rintro ⟨j,hj,⟨h1,hj1⟩,h2,hj2⟩
      exact ⟨⟨h1,h2⟩,hj1.trans hj2.symm⟩
    · rintro ⟨⟨h1,h2⟩,he⟩
      exact ⟨f p.1,Finset.mem_image_of_mem f h1,⟨h1,rfl⟩,h2,he.symm⟩
  have hDis : (↑J : Set ℤ).PairwiseDisjoint G := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    exact hab (e1.symm.trans e2)
  have hColl : ((abcCollision S f).card:ℝ)=∑j∈J,(N j:ℝ)^2 := by
    rw [←hUnion,Finset.card_biUnion hDis,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [G,N,pow_two]
  simpa [←hColl,J] using hCS

/-- Exact distance implied by equality of actual floor cells. -/
theorem abc_same_floor_close {d x y:ℝ}(hd:0<d)(hh:spFloor d x=spFloor d y) : |x-y|<d := by
  have hx := spFloor_error hd x
  have hy := spFloor_error hd y
  rw [hh] at hx
  exact abs_lt.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

/-- A δ-separated real set remains injective under any translated grid
quantization. This is what prevents collision multiplicities from being
silently lost in the asymmetric argument. -/
theorem abc_shift_floor_inj {d:ℝ}(hd:0<d)(A:Finset ℝ)
    (hSep:∀a∈A,∀b∈A,a≠b→d≤|a-b|)(c:ℝ):
    Set.InjOn (fun a=>spFloor d (a+c)) (↑A:Set ℝ) := by
  intro a ha b hb he
  by_contra hne
  have hh := abc_same_floor_close hd he
  have hD := hSep a ha b hb hne
  rw [show a+c-(b+c)=a-b by ring] at hh
  exact (not_lt_of_ge hD) hh

end
end R532
