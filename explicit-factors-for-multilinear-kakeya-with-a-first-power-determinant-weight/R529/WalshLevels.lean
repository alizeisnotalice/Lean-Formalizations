module
public import R529.FiniteWalsh
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace R529
open Finset Real
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

abbrev AxisBits (N:ℕ):=Bits (Fin N)

def bitLevel {N:ℕ}(a:AxisBits N):ℕ:=(univ.filter (fun i=>a i=true)).sup (fun i:Fin N=>i.val+1)

lemma bitLevel_le {N k:ℕ}(a:AxisBits N):
    bitLevel a≤k ↔ ∀i:Fin N,k ≤ i.val→a i=false:=by
  rw [bitLevel,Finset.sup_le_iff]
  constructor
  · intro h i hi
    cases he:a i
    · rfl
    · have H:=h i (mem_filter.mpr ⟨mem_univ _,he⟩)
      omega
  · intro h i hi
    by_contra! hlt
    have he:=h i (by omega)
    exact Bool.false_ne_true (he.symm.trans (mem_filter.mp hi).2)

lemma bitLevel_max {N:ℕ}(a:AxisBits N):bitLevel a≤N:=(bitLevel_le a).mpr fun i hi=>by omega

def lowBits (N k:ℕ):Finset (AxisBits N):=univ.filter (fun a=>bitLevel a≤k)

lemma lowBits_card_le (N k:ℕ):(lowBits N k).card≤2^k:=by
  classical
  let f:↥(lowBits N k)→(Fin k→Bool):=fun a j=>
    if h:j.val<N then a.val ⟨j.val,h⟩ else false
  have hf:Function.Injective f:=by
    intro a b h
    apply Subtype.ext
    funext j
    by_cases hj:j.val<k
    · have he:=congrFun h ⟨j.val,hj⟩
      simpa [f,j.isLt] using he
    · have ha:bitLevel a.val≤k:=(Finset.mem_filter.mp a.property).2
      have hb:bitLevel b.val≤k:=(Finset.mem_filter.mp b.property).2
      rw [(bitLevel_le _).mp ha j (le_of_not_gt hj),(bitLevel_le _).mp hb j (le_of_not_gt hj)]
  simpa [Fintype.card_fun,Fintype.card_bool] using Fintype.card_le_of_injective f hf

def axisPrior {N:ℕ}(K:ℕ)(a:AxisBits N):ℝ:=
  ((2:ℝ)^(K+1))⁻¹ * ((4:ℝ)^(bitLevel a-K))⁻¹

lemma axisPrior_pos {N:ℕ}(K:ℕ)(a:AxisBits N):0<axisPrior K a:=by unfold axisPrior;positivity

lemma axisPrior_log {N:ℕ}(K:ℕ)(a:AxisBits N):
    -log (axisPrior K a)=((K:ℝ)+1+2*((bitLevel a-K:ℕ):ℝ))*log 2:=by
  unfold axisPrior
  rw [log_mul (by positivity:((2:ℝ)^(K+1))⁻¹≠0) (by positivity:((4:ℝ)^(bitLevel a-K))⁻¹≠0)]
  rw [log_inv,log_inv,log_pow,log_pow,show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_add,Nat.cast_one]
  norm_num
  ring

lemma geometric_half_sum_eq (N:ℕ):(∑j∈range N,(1/2:ℝ)^j)=2-2*(1/2)^N:=by
  induction N with
  | zero=>norm_num
  | succ N ih=>rw [sum_range_succ,ih,pow_succ];ring
lemma geometric_half_sum_le (N:ℕ):(∑j∈range N,(1/2:ℝ)^j)≤2:=by
  rw [geometric_half_sum_eq]
  have hp:0≤(1/2:ℝ)^N:=by positivity
  linarith

lemma axisPrior_total {N:ℕ}(K:ℕ):
    (∑a:AxisBits N,axisPrior K a)≤1:=by
  classical
  let S:Finset (AxisBits N):=lowBits N K
  let f:AxisBits N→ℕ:=fun a=>bitLevel a-K
  have hsum:∀a∈S,axisPrior K a=((2:ℝ)^(K+1))⁻¹:=by
    intro a ha
    have h:= (mem_filter.mp ha).2
    simp [axisPrior,Nat.sub_eq_zero_of_le h]
  have hf:∀a∈Sᶜ, f a∈range (N+1):=by
    intro a ha
    exact mem_range.mpr ((Nat.sub_le ..).trans_lt (Nat.lt_succ_of_le (bitLevel_max a)))
  have hS:(∑a∈S,axisPrior K a)≤1/2:=by
    rw [sum_congr rfl hsum,sum_const,nsmul_eq_mul]
    have hcard:((S.card:ℕ):ℝ)≤(2:ℝ)^K:=by exact_mod_cast lowBits_card_le N K
    calc
      _≤(2:ℝ)^K*((2:ℝ)^(K+1))⁻¹:=mul_le_mul_of_nonneg_right hcard (by positivity)
      _=1/2:=by rw [pow_succ];field_simp
  have hshell (j:ℕ)(hj:0<j):
      (∑a∈Sᶜ.filter (fun a=>f a=j),axisPrior K a)≤(1/2:ℝ)^(j+1):=by
    let T:=Sᶜ.filter (fun a=>f a=j)
    have hsub:T⊆lowBits N (K+j):=by
      intro a ha
      have hf:bitLevel a-K=j:=(mem_filter.mp ha).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by omega⟩
    have hcard:((T.card:ℕ):ℝ)≤(2:ℝ)^(K+j):=by
      exact_mod_cast (card_le_card hsub).trans (lowBits_card_le N (K+j))
    have he:∀a∈T,axisPrior K a=((2:ℝ)^(K+1))⁻¹*((4:ℝ)^j)⁻¹:=by
      intro a ha
      unfold axisPrior
      rw [show bitLevel a-K=j from (mem_filter.mp ha).2]
    change (∑a∈T,axisPrior K a)≤_
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    calc
      _≤(2:ℝ)^(K+j)*(((2:ℝ)^(K+1))⁻¹*((4:ℝ)^j)⁻¹):=mul_le_mul_of_nonneg_right hcard (by positivity)
      _=_:=by
        rw [pow_add,pow_succ (2:ℝ) K,one_div_pow,pow_succ (2:ℝ) j,show (4:ℝ)^j=2^j*2^j by rw [←mul_pow];norm_num]
        field_simp
  have hzero:(∑a∈Sᶜ.filter (fun a=>f a=0),axisPrior K a)=0:=by
    have he:Sᶜ.filter (fun a=>f a=0)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hh:bitLevel a-K=0:=(mem_filter.mp ha).2
      have hn:a∉S:=mem_compl.mp (mem_filter.mp ha).1
      exact hn (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    simp [he]
  have hT:(∑a∈Sᶜ,axisPrior K a)≤1/2:=by
    rw [← sum_fiberwise_of_maps_to hf]
    calc
      _≤∑j∈range (N+1),if j=0 then 0 else (1/2:ℝ)^(j+1):=by
        apply sum_le_sum
        intro j hj
        by_cases h:j=0
        · subst j;simp [hzero]
        · rw [if_neg h]
          exact hshell j (Nat.pos_of_ne_zero h)
      _=∑j∈range N,(1/2:ℝ)^(j+2):=by
        rw [sum_range_succ']
        simp
      _≤1/2:=by
        simp_rw [pow_add]
        rw [←sum_mul]
        norm_num
        linarith [geometric_half_sum_le N]
  rw [← sum_add_sum_compl S (fun a=>axisPrior K a)]
  linarith

end
end R529
