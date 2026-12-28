module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
open Finset

namespace PTZ.R564R566
variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]

def countIndicator (F : Finset G) (x : G) : ℕ := if x∈F then 1 else 0

def pairCount (F G₁ : Finset G) (z : G) : ℕ :=
  ∑ x, countIndicator F x * countIndicator G₁ (z-x)

theorem countIndicator_sum (F : Finset G) :
    (∑ x,countIndicator F x)=F.card := by
  simp [countIndicator]

def countReflect (z : G) : G ≃ G where
  toFun x := z-x
  invFun x := z-x
  left_inv x := by simp
  right_inv x := by simp

theorem countIndicator_reflect_sum (F : Finset G) (z : G) :
    (∑ x,countIndicator F (z-x))=F.card := by
  rw [←countIndicator_sum F]
  exact (countReflect z).sum_comp (countIndicator F)

theorem pairCount_comm (F G₁ : Finset G) (z : G) :
    pairCount F G₁ z=pairCount G₁ F z := by
  unfold pairCount
  calc
    _ = ∑ x, countIndicator F (z-x)*countIndicator G₁ (z-(z-x)) := by
      symm; exact (countReflect z).sum_comp (fun x=>countIndicator F x*countIndicator G₁ (z-x))
    _ = _ := by apply sum_congr rfl; intro x hx; rw [show z-(z-x)=x by abel,mul_comm]

theorem pairCount_mass (F G₁ : Finset G) :
    (∑ z,pairCount F G₁ z)=F.card*G₁.card := by
  unfold pairCount
  rw [sum_comm]
  simp_rw [←mul_sum]
  have h : ∀ x:G,(∑ z,countIndicator G₁ (z-x))=G₁.card := by
    intro x
    rw [←countIndicator_sum G₁]
    exact (Equiv.subRight x).sum_comp (countIndicator G₁)
  simp_rw [h,←sum_mul,countIndicator_sum]

theorem pairCount_le_left (F G₁ : Finset G) (z : G) :
    pairCount F G₁ z≤F.card := by
  unfold pairCount
  rw [←countIndicator_sum F]
  apply sum_le_sum
  intro x hx; unfold countIndicator; split_ifs <;> simp

theorem pairCount_le_right (F G₁ : Finset G) (z : G) :
    pairCount F G₁ z≤G₁.card := by rw [pairCount_comm]; exact pairCount_le_left _ _ _

def translateCountSet (F : Finset G) (h : G) : Finset G :=
  F.image (fun x=>x+h)

theorem mem_translateCountSet (F : Finset G) (h z : G) :
    z∈translateCountSet F h ↔ z-h∈F := by
  simp only [translateCountSet,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa using hx
  · intro hz; exact ⟨z-h,hz,by abel⟩

theorem translateCountSet_card (F : Finset G) (h : G) :
    (translateCountSet F h).card=F.card := by
  unfold translateCountSet
  exact card_image_of_injective F (add_left_injective h)

theorem pairCount_translate (F G₁ : Finset G) (h z : G) :
    pairCount (translateCountSet F h) G₁ z=pairCount F G₁ (z-h) := by
  unfold pairCount
  calc
    _ = ∑ x,countIndicator (translateCountSet F h) (x+h)*countIndicator G₁ (z-(x+h)) := by
      symm; exact Equiv.sum_comp (Equiv.addRight h) (fun x=>countIndicator (translateCountSet F h) x*countIndicator G₁ (z-x))
    _ = _ := by
      apply sum_congr rfl; intro x hx
      rw [show z-(x+h)=z-h-x by abel]
      simp [countIndicator,mem_translateCountSet]

theorem truncCount_translate (F G₁ : Finset G) (h : G) (t : ℕ) :
    (∑ z,min t (pairCount (translateCountSet F h) G₁ z)) = ∑ z,min t (pairCount F G₁ z) := by
  simp_rw [pairCount_translate]
  exact (Equiv.subRight h).sum_comp (fun z=>min t (pairCount F G₁ z))

theorem countIndicator_union (F G₁ : Finset G) (h : Disjoint F G₁) (x : G) :
    countIndicator (F∪G₁) x=countIndicator F x+countIndicator G₁ x := by
  unfold countIndicator
  by_cases hF : x∈F <;> by_cases hG : x∈G₁
  · exact False.elim ((disjoint_left.mp h) hF hG)
  all_goals simp [hF,hG]

theorem pairCount_union_left (F₁ F₂ Q : Finset G) (h : Disjoint F₁ F₂) (z : G) :
    pairCount (F₁∪F₂) Q z=pairCount F₁ Q z+pairCount F₂ Q z := by
  unfold pairCount
  simp_rw [countIndicator_union _ _ h,add_mul,sum_add_distrib]

theorem pairCount_union_right (Q F₁ F₂ : Finset G) (h : Disjoint F₁ F₂) (z : G) :
    pairCount Q (F₁∪F₂) z=pairCount Q F₁ z+pairCount Q F₂ z := by
  rw [pairCount_comm Q,pairCount_union_left _ _ Q h,pairCount_comm F₁,pairCount_comm F₂]

theorem pairCount_decomposition (F G₁ : Finset G) (z : G) :
    pairCount F G₁ z = pairCount (F∩G₁) (F∪G₁) z + pairCount (F\G₁) (G₁\F) z := by
  let I := F∩G₁
  let A := F\G₁
  let B := G₁\F
  have hF : A∪I=F := by ext x; simp [A,I] <;> tauto
  have hG : B∪I=G₁ := by ext x; simp [B,I] <;> tauto
  have hJ : A∪(B∪I)=F∪G₁ := by ext x; simp [A,B,I] <;> tauto
  have hAI : Disjoint A I := by simp [A,I,disjoint_left] <;> tauto
  have hBI : Disjoint B I := by simp [B,I,disjoint_left] <;> tauto
  have hAB : Disjoint A B := by simp [A,B,disjoint_left] <;> tauto
  have hAJ : Disjoint A (B∪I) := disjoint_union_right.mpr ⟨hAB,hAI⟩
  calc
    _ = pairCount (A∪I) (B∪I) z := by rw [hF,hG]
    _ = pairCount I (A∪(B∪I)) z + pairCount A B z := by
      rw [pairCount_union_left _ _ _ hAI,
        pairCount_union_right _ _ _ hBI,pairCount_union_right _ _ _ hBI,
        pairCount_union_right _ _ _ hAJ,pairCount_union_right _ _ _ hBI,pairCount_comm I A]
      omega
    _ = _ := by rw [hJ]

end PTZ.R564R566
