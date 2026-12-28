module
public import R529.DyadicGrid

@[expose] public section
namespace R529
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def tensorBitEquiv (n N:ℕ):Bits (Fin n×Fin N)≃TensorBits n N where
  toFun a i j:=a (i,j)
  invFun a ij:=a ij.1 ij.2
  left_inv a:=by funext ij;cases ij;rfl
  right_inv a:=by funext i j;rfl

def tensorFlip {n N:ℕ}(i:Fin n)(j:Fin N)(a:TensorBits n N):TensorBits n N:=
  tensorBitEquiv n N (flipBit (i,j) ((tensorBitEquiv n N).symm a))

lemma tensorFlip_same_axis {n N:ℕ}(i:Fin n)(j:Fin N)(a:TensorBits n N):
    tensorFlip i j a i=flipBit j (a i):=by
  funext k
  by_cases h:k=j
  · subst k; simp [tensorFlip,tensorBitEquiv,flipBit]
  · simp [tensorFlip,tensorBitEquiv,flipBit,Function.update_of_ne,h]

lemma tensorFlip_other_axis {n N:ℕ}(i k:Fin n)(j:Fin N)(h:k≠i)(a:TensorBits n N):
    tensorFlip i j a k=a k:=by
  funext l
  simp [tensorFlip,tensorBitEquiv,flipBit,h]

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

def tensorCoeff {n N:ℕ}(f:TensorBits n N→E)(a:TensorBits n N):E:=
  walshCoeff (f∘tensorBitEquiv n N) ((tensorBitEquiv n N).symm a)

lemma tensorCoeff_formula {n N:ℕ}(f:TensorBits n N→E)(a:TensorBits n N):
    tensorCoeff f a=(Fintype.card (TensorBits n N):ℝ)⁻¹ •
      ∑x:TensorBits n N,walsh ((tensorBitEquiv n N).symm a) ((tensorBitEquiv n N).symm x) • f x:=by
  unfold tensorCoeff walshCoeff
  rw [Fintype.card_congr (tensorBitEquiv n N)]
  congr 1
  exact Fintype.sum_equiv (tensorBitEquiv n N) _ _ (fun x=>by simp)

lemma tensor_parseval {n N:ℕ}(f:TensorBits n N→E):
    (∑a:TensorBits n N,‖tensorCoeff f a‖^2)=
      (Fintype.card (TensorBits n N):ℝ)⁻¹*∑x:TensorBits n N,‖f x‖^2:=by
  let e:=tensorBitEquiv n N
  have h:=walsh_parseval (f∘e)
  rw [Fintype.card_congr e] at h
  rw [← Equiv.sum_comp e (fun a=>‖tensorCoeff f a‖^2),← Equiv.sum_comp e (fun x=>‖f x‖^2)]
  simpa [tensorCoeff,e,Function.comp_def] using h

lemma tensor_tail {n N:ℕ}(f g:TensorBits n N→E)(i:Fin n)(k:ℕ)
    (hg:∀j:Fin N,k ≤ j.val→∀a,g (tensorFlip i j a)=g a):
    (∑a:TensorBits n N,if k < bitLevel (a i) then ‖tensorCoeff f a‖^2 else 0)≤
      (Fintype.card (TensorBits n N):ℝ)⁻¹*∑x:TensorBits n N,‖f x-g x‖^2:=by
  classical
  let e:=tensorBitEquiv n N
  let J:Finset (Fin n×Fin N):=univ.filter (fun ij=>ij.1=i ∧ k ≤ ij.2.val)
  have h:=walsh_tail_bound (f∘e) (g∘e) J (fun ij hij x=>by
    obtain ⟨hi,hj⟩:ij.1=i ∧ k ≤ ij.2.val:=(mem_filter.mp hij).2
    rcases ij with ⟨l,j⟩
    dsimp at hi hj
    subst l
    simpa [Function.comp_def,tensorFlip,e] using hg j hj (e x))
  rw [Fintype.card_congr e] at h
  rw [← Equiv.sum_comp e (fun a=>if k < bitLevel (a i) then ‖tensorCoeff f a‖^2 else 0),
    ← Equiv.sum_comp e (fun x=>‖f x-g x‖^2)]
  apply le_trans _ h
  apply sum_le_sum
  intro x hx
  have he:k < bitLevel (e x i) ↔ ∃j∈J,x j=true:=by
    rw [← not_le,bitLevel_le]
    push_neg
    constructor
    · rintro ⟨j,hj,htrue⟩
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,rfl,hj⟩,by simpa [e,tensorBitEquiv] using htrue⟩
    · rintro ⟨⟨l,j⟩,hJ,htrue⟩
      obtain ⟨hi,hk⟩:l=i∧k ≤ j.val:=(mem_filter.mp hJ).2
      subst l
      exact ⟨j,hk,by simpa [e,tensorBitEquiv] using htrue⟩
  by_cases hX:k < bitLevel (e x i)
  · rw [if_pos hX,if_pos (he.mp hX)];simp [tensorCoeff,e]
  · rw [if_neg hX,if_neg (fun h=>hX (he.mpr h))]
end
end R529
