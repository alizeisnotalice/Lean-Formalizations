module
public import R532.ActualABCSignedBand
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1500000

def abcReflectIndex (n:ℕ)(s x:ℤ):ℤ:=if s=1 then x else 2^n-x
def abcCompressIndex (n:ℕ)(s m x:ℤ):ℤ:=abcReflectIndex n s x/m
def abcReflectShift (s:ℤ):ℝ:=if s=1 then 0 else 1

theorem abcReflectIndex_injective (n:ℕ)(s:ℤ):Function.Injective (abcReflectIndex n s):=by
  intro x y h
  by_cases hs:s=1
  · simpa[abcReflectIndex,hs] using h
  · dsimp[abcReflectIndex] at h;rw[if_neg hs,if_neg hs] at h;omega

theorem abcCompress_range (n:ℕ){s m x:ℤ}(hm:0 < m)
    (hx:delta n*(x:ℝ)∈Icc (0:ℝ) 1):
    delta n*(abcCompressIndex n s m x:ℝ)∈Icc (0:ℝ) 1:=by
  have hd:=delta_pos n
  have hmp:=delta_mul_pow n
  have hx0:0 ≤ x:=by exact_mod_cast nonneg_of_mul_nonneg_right hx.1 hd
  have hx1:x ≤ (2:ℤ)^n:=by
    exact_mod_cast (le_of_mul_le_mul_left (hx.2.trans_eq hmp.symm) hd)
  let t:=abcReflectIndex n s x
  have ht:0 ≤ t∧t ≤ (2:ℤ)^n:=by
    by_cases hs:s=1 <;> simp[abcReflectIndex,t,hs] <;> omega
  have hq:0 ≤ t/m:=Int.ediv_nonneg ht.1 hm.le
  have hq1:t/m ≤ t:=Int.ediv_le_self _ ht.1
  constructor
  · exact mul_nonneg hd.le (by exact_mod_cast hq)
  · have H:((abcCompressIndex n s m x:ℤ):ℝ) ≤ (2:ℝ)^n:=by exact_mod_cast hq1.trans ht.2
    exact (mul_le_mul_of_nonneg_left H hd.le).trans_eq hmp

theorem abcReflectIndex_physical (n:ℕ){s x:ℤ}(hs:s=1∨s= -1):
    delta n*(abcReflectIndex n s x:ℝ)=s*(delta n*(x:ℝ))+abcReflectShift s:=by
  rcases hs with rfl|rfl
  · simp[abcReflectIndex,abcReflectShift]
  · simp only[abcReflectIndex,abcReflectShift,show (-1:ℤ)≠1 by norm_num,if_false,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_mul,one_mul,mul_sub,delta_mul_pow]
    ring

theorem abcCompress_error (n:ℕ){s m x:ℤ}(hm:0 < m)(hs:s=1∨s= -1):
    |delta n*(abcCompressIndex n s m x:ℝ)-
      (s*(delta n*(x:ℝ))+abcReflectShift s)/(m:ℝ)| ≤ delta n:=by
  have hd:=delta_pos n
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  let t:=abcReflectIndex n s x
  have hmod:0 ≤ t%m:=Int.emod_nonneg _ hm.ne'
  have hmod1:t%m < m:=Int.emod_lt_of_pos _ hm
  have hRmod:0 ≤ ((t%m:ℤ):ℝ):=by exact_mod_cast hmod
  have hRmod1:((t%m:ℤ):ℝ) < m:=by exact_mod_cast hmod1
  have he:((t/m:ℤ):ℝ)*(m:ℝ)+((t%m:ℤ):ℝ)=t:=by exact_mod_cast (show t/m*m+t%m=t by rw[add_comm];exact Int.emod_add_ediv_mul t m)
  rw[←abcReflectIndex_physical n hs]
  change |delta n*((t/m:ℤ):ℝ)-delta n*(t:ℝ)/(m:ℝ)| ≤ delta n
  rw[show delta n*((t/m:ℤ):ℝ)-delta n*(t:ℝ)/(m:ℝ)= -(delta n*((t%m:ℤ):ℝ)/(m:ℝ)) by
    field_simp
    linarith only[he]]
  rw[abs_neg,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ hmR).2 (mul_le_mul_of_nonneg_left hRmod1.le hd.le)

theorem abcCompress_fiber (n:ℕ)(s m:ℤ)(hm:0 < m)(X:Finset ℤ)(z:ℤ):
    ((X.filter (fun x=>abcCompressIndex n s m x=z)).card:ℝ) ≤ (m:ℝ):=by
  let F:=X.filter (fun x=>abcCompressIndex n s m x=z)
  let f(x:ℤ):ℤ:=abcReflectIndex n s x%m
  have hInj:Set.InjOn f (↑F:Set ℤ):=by
    intro x hx y hy he
    apply abcReflectIndex_injective n s
    have hx':abcReflectIndex n s x/m=z:=(Finset.mem_filter.mp hx).2
    have hy':abcReflectIndex n s y/m=z:=(Finset.mem_filter.mp hy).2
    change abcReflectIndex n s x%m=abcReflectIndex n s y%m at he
    have hxE:=Int.emod_add_ediv_mul (abcReflectIndex n s x) m
    have hyE:=Int.emod_add_ediv_mul (abcReflectIndex n s y) m
    rw[hx',he] at hxE
    rw[hy'] at hyE
    exact hxE.symm.trans hyE
  have hSub:F.image f⊆Finset.Ico 0 m:=by
    intro w hw
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩
  have H:F.card ≤ (Finset.Ico 0 m).card:=by rw[←Finset.card_image_of_injOn hInj];exact Finset.card_le_card hSub
  rw[Int.card_Ico,sub_zero] at H
  have HH:(F.card:ℤ) ≤ (m.toNat:ℤ):=Int.ofNat_le.mpr H
  rw[Int.toNat_of_nonneg hm.le] at HH
  exact_mod_cast HH

end
end R532.OS29
