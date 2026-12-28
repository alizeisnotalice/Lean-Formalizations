module
public import R529.FiniteEntropy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section
namespace R529
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Bits (ι:Type*) := ι→Bool

def bitSign (a b:Bool):ℝ := if a && b then -1 else 1

def walsh (a b:Bits ι):ℝ:=∏i,bitSign (a i) (b i)

lemma bitSign_sq (a b:Bool):bitSign a b^2=1:=by cases a <;> cases b <;> norm_num [bitSign]
lemma walsh_sq (a b:Bits ι):walsh a b^2=1:=by
  rw [walsh,← Finset.prod_pow];simp [bitSign_sq]

lemma walsh_comm (a b:Bits ι):walsh a b=walsh b a:=by
  unfold walsh
  apply prod_congr rfl
  intro i hi
  cases a i <;> cases b i <;> rfl

lemma bitSign_orthogonal (a b:Bool):
    (∑c:Bool,bitSign c a*bitSign c b)=if a=b then 2 else 0:=by
  cases a <;> cases b <;> norm_num [bitSign,Fintype.sum_bool]

lemma walsh_orthogonal (a b:Bits ι):
    (∑c:Bits ι,walsh c a*walsh c b)=if a=b then (Fintype.card (Bits ι):ℝ) else 0:=by
  simp_rw [walsh,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (c:Bool)=>bitSign c (a i)*bitSign c (b i))]
  simp_rw [bitSign_orthogonal]
  by_cases hab:a=b
  · subst b
    simp [Fintype.card_fun, Fintype.card_bool]
  · obtain ⟨i,hi⟩:∃i,a i≠b i:=by
      by_contra! h
      exact hab (funext h)
    rw [if_neg hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

def walshCoeff (f:Bits ι→E)(a:Bits ι):E:=(Fintype.card (Bits ι):ℝ)⁻¹ • ∑x,walsh a x • f x

lemma walsh_reconstruct (f:Bits ι→E)(x:Bits ι):
    (∑a:Bits ι,walsh a x • walshCoeff f a)=f x:=by
  let N:ℝ:=Fintype.card (Bits ι)
  have hN:N≠0:=by dsimp [N];exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Bits ι)≠0)
  calc
    _=N⁻¹ • ∑a:Bits ι,∑y:Bits ι,(walsh a x*walsh a y) • f y:=by
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro a ha
      simp only [walshCoeff,smul_sum,smul_smul]
      apply sum_congr rfl
      intro y hy
      congr 1
      dsimp [N];ring
    _=N⁻¹ • ∑y:Bits ι,(∑a:Bits ι,walsh a x*walsh a y) • f y:=by
      congr 1
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    _=f x:=by
      simp_rw [walsh_orthogonal,ite_smul,zero_smul]
      rw [Finset.sum_ite_eq]
      simp [N,smul_smul,hN]

theorem walsh_parseval (f:Bits ι→E):
    (∑a:Bits ι,‖walshCoeff f a‖^2)=
    (Fintype.card (Bits ι):ℝ)⁻¹ * ∑x:Bits ι,‖f x‖^2:=by
  let N:ℝ:=Fintype.card (Bits ι)
  calc
    _=N⁻¹*∑a:Bits ι,∑x:Bits ι,walsh a x*inner ℝ (walshCoeff f a) (f x):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [←real_inner_self_eq_norm_sq]
      conv_lhs => rhs;rw [walshCoeff]
      simp only [real_inner_smul_right,inner_sum,Finset.mul_sum]
      dsimp [N]
    _=N⁻¹*∑x:Bits ι,inner ℝ (∑a:Bits ι,walsh a x • walshCoeff f a) (f x):=by
      congr 1
      rw [Finset.sum_comm]
      simp_rw [sum_inner,real_inner_smul_left]
    _=_:=by simp_rw [walsh_reconstruct,real_inner_self_eq_norm_sq];rfl

lemma walshCoeff_sub (f g:Bits ι→E)(a:Bits ι):
    walshCoeff (fun x=>f x-g x) a=walshCoeff f a-walshCoeff g a:=by
  simp [walshCoeff,smul_sub,sum_sub_distrib]

end
end R529
