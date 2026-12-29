module
public import R532.ActualRWTubeletLowMass

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletTotal_fine_lower {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}(hU:0<U)(hV:0<V)(hK:0<K)
    (hUw:(U:ℝ)*w=1)(hScale:((V*K:ℕ):ℝ)*δ=w)(hW:5≤V*K)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {b:ℝ}(hb:0<b){a C:ℝ}
    (hR:∀t∈T,a≤(rwFourRichParents P v δ V b t).card)
    (hC:∀t∈T,((P.image (rwParent (V*K))).filter (fun Q=>rwClosedSixIncidence w w Q (rwParent (V*K) t))).card≤C)
    (hSmall:126*C≤a):
    (a/2)*T.card≤rwTubeletTotalIncidence δ w U (V*K) V P T v (b/63) 15:=by
  rw [rwTubeletTotalIncidence_perTube]
  calc
    _=∑t∈T,(a/2:ℝ):=by simp [nsmul_eq_mul,mul_comm]
    _≤_:=Finset.sum_le_sum (fun t ht=>rwTubeletFineRows_active_lower hδ hw hU hV hK hUw hScale hW P T v hv hP ht
      (hT t ht) hb (hR t ht) (hC t ht) hSmall)

theorem rwTubeletTotal_low_sum (δ w:ℝ)(U W V S:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ):
    rwTubeletTotalIncidence δ w U W V P T v β ((S:ℝ)+2)=
    ∑t∈T,∑q∈P.image (rwParent V),(rwTubeletLowMultiplicity δ w U W V S P T v β t q:ℝ):=by
  rw [rwTubeletTotalIncidence_perTube]
  apply Finset.sum_congr rfl
  intro t ht
  change (∑a∈rwTubeletLowRows δ w U W V S P T v β t,((rwTubeletRichParents δ w U W V P v β a.1 (rwParent U t) a.2).card:ℝ))=_
  exact_mod_cast rwTubeletLow_count_sum δ w U W V S P T v β t

theorem rwLowMultiplicity_dyadic_sum {X:Type*}[DecidableEq X]
    (Q:Finset X)(g:X→ℕ)(L:ℕ)(hL:∀q∈Q,g q<2^L):
    (∑q∈Q,(g q:ℝ))≤2*(∑j∈Finset.range L,(2:ℝ)^j*((Q.filter (fun q=>2^j≤g q)).card:ℝ)):=by
  have hBound(q:X)(hq:q∈Q):
      (g q:ℝ)≤2*∑j∈Finset.range L, if 2^j≤g q then (2:ℝ)^j else 0:=by
    by_cases h:g q=0
    · rw [h,Nat.cast_zero];positivity
    · let k:=Nat.log 2 (g q)
      have h₁:=Nat.pow_log_le_self 2 h
      have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (g q)
      have hk:k<L:=by
        apply lt_of_not_ge
        intro he
        have H:=Nat.pow_le_pow_right (by norm_num : 0<2) he
        exact (not_lt_of_ge (H.trans h₁)) (hL q hq)
      have hu:k∈Finset.range L:=Finset.mem_range.mpr hk
      have hC:(2:ℝ)^k≤∑j∈Finset.range L, if 2^j≤g q then (2:ℝ)^j else 0:=by
        have H:=Finset.single_le_sum (s:=Finset.range L) (f:=fun j=>if 2^j≤g q then (2:ℝ)^j else 0)
          (fun j _=>by split_ifs <;> positivity) hu
        rw [if_pos (show 2^k≤g q from h₁)] at H
        exact H
      have hQ:(g q:ℝ)≤2*(2:ℝ)^k:=by
        rw [mul_comm,←pow_succ]
        exact_mod_cast h₂.le
      exact hQ.trans (mul_le_mul_of_nonneg_left hC (by norm_num))
  calc
    _≤∑q∈Q,2*∑j∈Finset.range L, if 2^j≤g q then (2:ℝ)^j else 0:=Finset.sum_le_sum hBound
    _=2*(∑j∈Finset.range L,(2:ℝ)^j*((Q.filter (fun q=>2^j≤g q)).card:ℝ)):=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

theorem rwTubeletTotal_low_dyadic {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K S R:ℕ}
    (hU:0<U)(hUw:(U:ℝ)*w=1)(hV:0<V)(hK:0<K)(hScale:((V*K:ℕ):ℝ)*δ=w)
    (hS:4≤S)(hR:0<R)(hVR:S*R=V)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p){β:ℝ}(hβ:0<β)
    (hT:∀t∈T,|δ*t.1| ≤1):
    let L:=Nat.log 2 (7*S)+1
    let A:=P.image (rwParent S)
    let a:=rwWeightedParentMass P v S
    rwTubeletTotalIncidence δ w U (V*K) V P T v β ((S:ℝ)+2) ≤
    2*(∑j∈Finset.range L,(2:ℝ)^j*∑t∈T,
      ((rwFourRichParents A a ((S:ℝ)*δ) R ((2:ℝ)^j*β) (rwParent S t)).card:ℝ)):=by
  let L:=Nat.log 2 (7*S)+1
  let A:=P.image (rwParent S)
  let a:=rwWeightedParentMass P v S
  let g(t q:ℤ×ℤ):ℕ:=rwTubeletLowMultiplicity δ w U (V*K) V S P T v β t q
  let Q:=P.image (rwParent V)
  have hQ:A.image (rwParent R)=Q:=by
    unfold A Q
    rw [Finset.image_image,←hVR]
    exact Finset.image_congr (fun _ _=>rwParent_compose (show 0<S by omega) hR _)
  have hG:∀t q,g t q<2^L:=fun t q=>
    (rwTubeletLowMultiplicity_bound hδ hw hV hK hScale hS P T v β t q).trans_lt
      (Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (7*S))
  have hC(t:ℤ×ℤ)(ht:t∈T)(j:ℕ):
      Q.filter (fun q=>2^j≤g t q)⊆rwFourRichParents A a ((S:ℝ)*δ) R ((2:ℝ)^j*β) (rwParent S t):=by
    intro q hq
    obtain ⟨hqQ,hqG⟩:=Finset.mem_filter.mp hq
    have hG':(2:ℝ)^j≤(g t q:ℝ):=by exact_mod_cast hqG
    have hM:=rwTubeletLowMultiplicity_mass (K:=K) hδ hw hU hUw hS hR hVR P T v hv β t q (hT t ht)
    exact Finset.mem_filter.mpr ⟨hQ.symm ▸ hqQ,(mul_le_mul_of_nonneg_right hG' hβ.le).trans
      ((by rw [mul_comm];exact hM) : (g t q:ℝ)*β≤_)⟩
  rw [rwTubeletTotal_low_sum]
  calc
    _≤∑t∈T,2*(∑j∈Finset.range L,(2:ℝ)^j*((Q.filter (fun q=>2^j≤g t q)).card:ℝ)):=
      Finset.sum_le_sum (fun t ht=>rwLowMultiplicity_dyadic_sum Q (g t) L (fun q _=>hG t q))
    _≤∑t∈T,2*(∑j∈Finset.range L,(2:ℝ)^j*((rwFourRichParents A a ((S:ℝ)*δ) R ((2:ℝ)^j*β) (rwParent S t)).card:ℝ)):=by
      apply Finset.sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hC t ht j)) (by positivity)
    _=_:=by rw [←Finset.mul_sum,Finset.sum_comm];congr 1;apply Finset.sum_congr rfl;intro j hj;rw [Finset.mul_sum]

end
end R532
