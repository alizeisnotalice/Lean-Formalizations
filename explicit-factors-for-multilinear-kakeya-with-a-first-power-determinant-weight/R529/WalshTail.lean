module
public import R529.TensorEntropy

@[expose] public section
namespace R529
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def flipBit (j:ι)(x:Bits ι):Bits ι:=Function.update x j (!x j)

lemma flipBit_same (j:ι)(x:Bits ι):flipBit j x j=(!x j):=by simp [flipBit]
lemma flipBit_other (j i:ι)(h:i≠j)(x:Bits ι):flipBit j x i=x i:=Function.update_of_ne h _ _
lemma flipBit_involutive (j:ι):Function.Involutive (flipBit j):=by
  intro x
  funext i
  by_cases h:i=j
  · subst i;simp [flipBit]
  · rw [flipBit_other _ _ h,flipBit_other _ _ h]

def flipEquiv (j:ι):Bits ι≃Bits ι:=(flipBit_involutive j).toPerm _
lemma flipEquiv_apply (j:ι)(x:Bits ι):flipEquiv j x=flipBit j x:=rfl

lemma walsh_flip (a x:Bits ι)(j:ι)(hj:a j=true):
    walsh a (flipBit j x)=-walsh a x:=by
  unfold walsh
  rw [← Finset.mul_prod_erase _ _ (mem_univ j),← Finset.mul_prod_erase _ _ (mem_univ j)]
  have he:(∏i∈(univ:Finset ι).erase j,bitSign (a i) (flipBit j x i))=
      ∏i∈(univ:Finset ι).erase j,bitSign (a i) (x i):=by
    apply prod_congr rfl
    intro i hi
    rw [flipBit_other _ _ (mem_erase.mp hi).1]
  rw [he,flipBit_same,hj]
  cases x j <;> simp [bitSign]

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

lemma walshCoeff_flip_zero (g:Bits ι→E)(a:Bits ι)(j:ι)(hj:a j=true)
    (hg:∀x,g (flipBit j x)=g x):walshCoeff g a=0:=by
  let S:=∑x:Bits ι,walsh a x • g x
  have he:S=-S:=by
    calc
      S=∑x:Bits ι,walsh a (flipBit j x) • g (flipBit j x):=by
        symm
        exact Equiv.sum_comp (flipEquiv j) (fun x=>walsh a x • g x)
      _=-S:=by simp_rw [walsh_flip a _ j hj,hg,neg_smul,sum_neg_distrib];rfl
  have h0:S=0:=by
    have h:(2:ℝ) • S=0:=by rw [two_smul]; nth_rw 2 [he]; exact add_neg_cancel S
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  rw [walshCoeff,show (∑x,walsh a x • g x)=S from rfl,h0,smul_zero]

/-- Exact finite Parseval controls the mass of coefficient indices
which use any forbidden bit, by the mean-square approximation error. -/
theorem walsh_tail_bound (f g:Bits ι→E)(J:Finset ι)
    (hg:∀j∈J,∀x,g (flipBit j x)=g x):
    (∑a:Bits ι,if ∃j∈J,a j=true then ‖walshCoeff f a‖^2 else 0)≤
    (Fintype.card (Bits ι):ℝ)⁻¹*∑x:Bits ι,‖f x-g x‖^2:=by
  rw [← walsh_parseval (fun x=>f x-g x)]
  apply sum_le_sum
  intro a ha
  by_cases h:∃j∈J,a j=true
  · obtain ⟨j,hj,haj⟩:=h
    rw [if_pos ⟨j,hj,haj⟩,walshCoeff_sub,walshCoeff_flip_zero g a j haj (hg j hj),sub_zero]
  · rw [if_neg h]
    positivity

end
end R529
