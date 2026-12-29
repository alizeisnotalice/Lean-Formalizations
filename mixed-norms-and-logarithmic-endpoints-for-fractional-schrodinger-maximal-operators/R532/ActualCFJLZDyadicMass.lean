module
public import R532.ActualCFJLZBetaTreeWindow

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

def dyadicMassClass {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ)(q:ℝ)(j:ℕ)(z:X):Finset ι :=
  S.filter (fun i=>q*(2:ℝ)^j ≤ a i z ∧ a i z<q*(2:ℝ)^(j+1))

theorem dyadicMassClass_mem {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ)(q:ℝ)(j:ℕ)(z:X)(i:ι):
    i∈dyadicMassClass S a q j z ↔ i∈S ∧ q*(2:ℝ)^j ≤ a i z ∧ a i z<q*(2:ℝ)^(j+1):=
  Finset.mem_filter

theorem dyadic_bin_exists {q x:ℝ}(hq:0<q)(hlo:q≤x)(J:ℕ)(hhi:x<q*2^J):
    ∃j<J,q*2^j ≤ x ∧ x<q*2^(j+1) := by
  let P:=fun j:ℕ=>x<q*(2:ℝ)^j
  have hP:∃j,P j:=⟨J,hhi⟩
  let j:=Nat.find hP
  have hJ:j≤J:=Nat.find_min' hP hhi
  have hh:P j:=Nat.find_spec hP
  have hj:0<j:=by
    by_contra! h
    have he:j=0:=by omega
    rw [he] at hh
    exact (not_lt_of_ge hlo) (by simpa [P] using hh)
  refine ⟨j-1,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min hP (by omega :j-1<j))
  · simpa only [show j-1+1=j by omega] using hh

theorem dyadicMassClass_partition {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ){q:ℝ}(hq:0<q)(J:ℕ)(z:X)
    (hUpper:∀i∈S,a i z<q*2^J):
    (Finset.range J).biUnion (fun j=>dyadicMassClass S a q j z)=S.filter (fun i=>q≤a i z) := by
  ext i
  simp only [Finset.mem_biUnion,dyadicMassClass_mem,Finset.mem_range,Finset.mem_filter]
  constructor
  · rintro ⟨j,hj,hi,hl,hh⟩
    have hpow:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
    exact ⟨hi,(by nlinarith only [mul_le_mul_of_nonneg_left hpow hq.le] : q≤q*2^j).trans hl⟩
  · rintro ⟨hi,hl⟩
    obtain ⟨j,hj,hj1,hj2⟩:=dyadic_bin_exists hq hl J (hUpper i hi)
    exact ⟨j,hj,hi,hj1,hj2⟩

theorem dyadicMassClass_disjoint {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ){q:ℝ}(hq:0<q)(z:X)
    {j k:ℕ}(hjk:j≠k):
    Disjoint (dyadicMassClass S a q j z) (dyadicMassClass S a q k z):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h1: q*(2:ℝ)^j ≤ a i z ∧ a i z<q*(2:ℝ)^(j+1):=(dyadicMassClass_mem S a q j z i).mp hi |>.2
  have h2: q*(2:ℝ)^k ≤ a i z ∧ a i z<q*(2:ℝ)^(k+1):=(dyadicMassClass_mem S a q k z i).mp hj |>.2
  rcases lt_or_gt_of_ne hjk with hh|hh
  · have H:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤k by omega)) hq.le
    linarith only [h1.2,h2.1,H]
  · have H:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k+1≤j by omega)) hq.le
    linarith only [h2.2,h1.1,H]

theorem dyadicMassClass_sum_partition {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ){q:ℝ}(hq:0<q)(J:ℕ)(z:X)
    (hUpper:∀i∈S,a i z<q*2^J):
    ∑j∈Finset.range J,∑i∈dyadicMassClass S a q j z,a i z =
      ∑i∈S.filter (fun i=>q≤a i z),a i z :=by
  rw [←dyadicMassClass_partition S a hq J z hUpper,Finset.sum_biUnion]
  intro j hj k hk hne
  exact dyadicMassClass_disjoint S a hq z hne

theorem mass_above_threshold {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ){q:ℝ}(hq:0≤q)(z:X):
    (∑i∈S,a i z)-(S.card:ℝ)*q ≤ ∑i∈S.filter (fun i=>q≤a i z),a i z :=by
  have hle: ∑i∈S.filter (fun i=>¬q≤a i z),a i z ≤ (S.card:ℝ)*q:=by
    calc
      _≤∑i∈S.filter (fun i=>¬q≤a i z),q:=Finset.sum_le_sum (fun i hi=>(lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
      _=((S.filter (fun i=>¬q≤a i z)).card:ℝ)*q:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le S _) hq
  have H:=Finset.sum_filter_add_sum_filter_not (s:=S) (p:=fun i=>q≤a i z) (f:=fun i=>a i z)
  linarith

theorem dyadicMassClass_large {ι X:Type*}(S:Finset ι)(a:ι→X→ℝ){q:ℝ}(hq:0<q)(J:ℕ)(hJ:0<J)(z:X)
    (hUpper:∀i∈S,a i z<q*2^J){R:ℝ}
    (hR: R≤(∑i∈S,a i z)-(S.card:ℝ)*q):
    ∃j<J,R/J ≤ ∑i∈dyadicMassClass S a q j z,a i z := by
  by_contra! h
  have hsum:=Finset.sum_lt_sum_of_nonempty (s:=Finset.range J) (f:=fun j=>∑i∈dyadicMassClass S a q j z,a i z)
    (g:=fun _=>R/J) ⟨0,Finset.mem_range.mpr hJ⟩ (fun j hj=>h j (Finset.mem_range.mp hj))
  rw [dyadicMassClass_sum_partition S a hq J z hUpper] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have hJr:(J:ℝ)≠0:=by exact_mod_cast hJ.ne'
  rw [mul_div_cancel₀ _ hJr] at hsum
  linarith only [hsum,hR,mass_above_threshold S a hq.le z]

theorem dyadicMassClass_card_measurable {ι X:Type*}[MeasurableSpace X](S:Finset ι)
    (a:ι→X→ℝ)(ha:∀i∈S,Measurable (a i))(q:ℝ)(j:ℕ):
    Measurable (fun z=>(dyadicMassClass S a q j z).card) :=by
  classical
  have hFun: (fun z=>(dyadicMassClass S a q j z).card)=
      fun z=>∑i∈S,({x|q*(2:ℝ)^j ≤ a i x ∧ a i x<q*2^(j+1)}:Set X).indicator (fun _=>1: X→ℕ) z:=by
    funext z
    simp [dyadicMassClass,Finset.sum_filter,Set.indicator]
  rw [hFun]
  exact Finset.measurable_fun_sum _ (fun i hi=>measurable_const.indicator
    ((measurableSet_le measurable_const (ha i hi)).inter
      (measurableSet_lt (ha i hi) measurable_const)))

theorem dyadicMassClass_sum_measurable {ι X:Type*}[MeasurableSpace X](S:Finset ι)
    (a:ι→X→ℝ)(ha:∀i∈S,Measurable (a i))(q:ℝ)(j:ℕ):
    Measurable (fun z=>∑i∈dyadicMassClass S a q j z,a i z) :=by
  classical
  have hFun: (fun z=>∑i∈dyadicMassClass S a q j z,a i z)=
      fun z=>∑i∈S,({x|q*(2:ℝ)^j ≤ a i x ∧ a i x<q*2^(j+1)}:Set X).indicator (a i) z:=by
    funext z
    simp only [dyadicMassClass,Finset.sum_filter,Set.indicator,Set.mem_ofPred_eq]
    apply Finset.sum_congr rfl
    intro i hi; by_cases h : q*(2:ℝ)^j ≤ a i z ∧ a i z < q*2^(j+1) <;> simp [h]
  rw [hFun]
  exact Finset.measurable_fun_sum _ (fun i hi=>(ha i hi).indicator
    ((measurableSet_le measurable_const (ha i hi)).inter
      (measurableSet_lt (ha i hi) measurable_const)))

end R532.CFJLZSelection
