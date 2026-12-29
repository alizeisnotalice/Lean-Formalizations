module
public import R532.ActualSPBinarySwitch
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- The genuine threshold-sum encoding is injective.  At the largest
changed level the signed physical displacement dominates all smaller
actual leaf displacements. -/
theorem spBinarySum_injective {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e)(hS:S.Nonempty)(hP:spProfile T N S b e)(hT:0<T)
    {x y:ℕ→ℕ}(hx:∀k<N,x k<2^(T-e k))(hy:∀k<N,y k<2^(T-e k))
    (hOutside:∀k≥N,x k=y k)(hEq:spBinarySum L x=spBinarySum L y):
    x=y:=by
  by_contra! hxy
  let J:Finset ℕ:=(Finset.range N).filter (fun j=>x j≠y j)
  have hJ:J.Nonempty:=by
    by_contra! he
    have H:∀k,x k=y k:=by
      intro k
      by_cases hk:k<N
      · by_contra! hn
        have HH:k∈J:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hn⟩
        simpa [he] using HH
      · exact hOutside k (by omega)
    exact hxy (funext H)
  let j:=J.max' hJ
  have hjJ:j∈J:=Finset.max'_mem _ _
  have hj:j<N:=Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1
  have hjNe:x j≠y j:=(Finset.mem_filter.mp hjJ).2
  have hEnd:spSwitch x y (j+1)=y:=by
    funext k
    by_cases hk:k<j+1
    · simp [spSwitch,hk]
    · have hSame:x k=y k:=by
        by_cases hkN:k<N
        · by_contra! hn
          have hK:k≤j:=Finset.le_max' J k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN,hn⟩)
          omega
        · exact hOutside k (by omega)
      simp [spSwitch,hk,hSame]
  obtain ⟨hb,he,hLower,hUpper⟩:=spSwitch_digit_cap L hS hP hx hy hj hjNe
  have hPrefix:=spSwitch_prefix_bound L hS hP hT hx hy j hj.le
  rw [hEnd,←hEq,abs_sub_comm] at hLower
  have he16:16≤ (2:ℝ)^(e j):=by
    exact_mod_cast (show 16≤2^(e j) by simpa using Nat.pow_le_pow_right (by norm_num:0<2) he)
  have hPos:0<(2^T:ℝ)^j:=by positivity
  have H:=hLower.trans hPrefix
  nlinarith only [H,mul_le_mul_of_nonneg_right he16 hPos.le,hPos]

def SPDigits (T N:ℕ)(e:ℕ→ℕ):Type:=∀k:Fin N,Fin (2^(T-e k.val))
instance (T N:ℕ)(e:ℕ→ℕ):Fintype (SPDigits T N e):=by unfold SPDigits;infer_instance

def spDigitsExtend {T N:ℕ}{e:ℕ→ℕ}(d:SPDigits T N e)(k:ℕ):ℕ:=
  if h:k<N then (d ⟨k,h⟩).val else 0

theorem spDigitsExtend_lt {T N:ℕ}{e:ℕ→ℕ}(d:SPDigits T N e):
    ∀k<N,spDigitsExtend d k<2^(T-e k):=by
  intro k hk
  simpa only [spDigitsExtend,dif_pos hk] using (d ⟨k,hk⟩).isLt

theorem spDigitsExtend_injective {T N:ℕ}{e:ℕ→ℕ}:
    Function.Injective (@spDigitsExtend T N e):=by
  intro x y h
  funext k
  apply Fin.ext
  have H:=congrFun h k.val
  simpa only [spDigitsExtend,dif_pos k.isLt] using H

theorem spLeafSum_mem (S:Finset ℕ)(f:ℕ→ℕ)(h:∀u,f u∈S):
    ∀M:ℕ,(∑u∈Finset.range M,f u)∈M • S:=by
  intro M
  induction M with
  |zero=>simp
  |succ M ih=>
    rw [Finset.sum_range_succ,succ_nsmul,add_comm]
    exact Finset.mem_add.mpr ⟨f M,h M,_,ih,Nat.add_comm _ _⟩

def spBinaryNatSum {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}(L:SPBinaryLeaf T N S b e)(x:ℕ→ℕ):ℕ:=
  ∑u∈Finset.range (2^T),L.leaf (spThresholdPath x u)

theorem spBinaryNatSum_cast {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e)(x:ℕ→ℕ):
    (spBinaryNatSum L x:ℝ)=spBinarySum L x:=by simp [spBinaryNatSum,spBinarySum,Nat.cast_sum]

/-- Actual cardinal lower bound for the genuine 2^T-fold integer
sumset from the simultaneous branch/gap profile. -/
theorem spBinaryCode_actual {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hP:spProfile T N S b e)(hT:0<T):
    (∏k:Fin N,2^(T-e k.val))≤ ((2^T) • S).card:=by
  obtain ⟨L⟩:=spBinaryLeaf_actual hS hP
  let F:SPDigits T N e→ℕ:=fun d=>spBinaryNatSum L (spDigitsExtend d)
  have hF:Function.Injective F:=by
    intro x y h
    apply spDigitsExtend_injective
    apply spBinarySum_injective L hS hP hT (spDigitsExtend_lt x) (spDigitsExtend_lt y)
    · intro k hk
      simp [spDigitsExtend,not_lt_of_ge hk]
    · have H:((F x):ℝ)=(F y:ℝ):=congrArg (fun n:ℕ=>(n:ℝ)) h
      simpa only [F,spBinaryNatSum_cast] using H
  have hMem:∀d:SPDigits T N e,F d∈(2^T) • S:=by
    intro d
    exact spLeafSum_mem S _ (fun u=>L.mem _) (2^T)
  have hCount: Fintype.card (SPDigits T N e)≤ ((2^T) • S).card:=
    Finset.card_le_card_of_injOn F (fun d _=>hMem d) hF.injOn
  simpa only [SPDigits,Fintype.card_pi,Fintype.card_fin] using hCount

end
end R532
