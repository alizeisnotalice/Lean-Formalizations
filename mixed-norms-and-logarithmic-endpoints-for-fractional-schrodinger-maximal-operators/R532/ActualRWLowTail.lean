module
public import R532.ActualRWTubeletHighAggregate
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- A genuine dyadic tail sum, instead of the invalid inference that
one half of a population is above a fixed fraction of its mean. -/
theorem rwRich_tail_sum {X:Type*}[DecidableEq X](T:Finset X)(N:X→ℕ)
    {a:ℕ}(ha:0<a){C:ℝ}(hC:0≤C)
    (hTail:∀k:ℕ,a≤k→((T.filter (fun t=>k≤N t)).card:ℝ)≤C/(k:ℝ)^3):
    (∑t∈T,(N t:ℝ))≤(a:ℝ)*T.card+4*C/(a:ℝ)^2:=by
  let H:=T.filter (fun t=>a≤N t)
  let L:=T.filter (fun t=>¬a≤N t)
  let f(t:X):ℕ:=Nat.log 2 (N t/a)
  let J:=H.image f
  have ha':0<(a:ℝ):=by exact_mod_cast ha
  have hMap:∀t∈H,f t∈J:=fun t ht=>Finset.mem_image_of_mem _ ht
  have hH: (∑t∈H,(N t:ℝ))≤4*C/(a:ℝ)^2:=by
    rw [←Finset.sum_fiberwise_of_maps_to hMap]
    have hBin(j:ℕ)(hj:j∈J):
        (∑t∈H.filter (fun t=>f t=j),(N t:ℝ))≤
          (2*C/(a:ℝ)^2)*((1:ℝ)/2)^j:=by
      let U:=H.filter (fun t=>f t=j)
      let k:ℕ:=2^j*a
      have hK:0<k:=Nat.mul_pos (by positivity) ha
      have hAk:a≤k:=by
        have H:0<(2:ℕ)^j:=by positivity
        have H':1≤(2:ℕ)^j:=Nat.succ_le_of_lt H
        dsimp[k]
        simpa using Nat.mul_le_mul_right a H'
      have hKR:0<(k:ℝ):=by exact_mod_cast hK
      have hBounds:∀t∈U,k≤N t∧N t<2*k:=by
        intro t ht
        obtain ⟨htH,hj⟩:=Finset.mem_filter.mp ht
        have hN:a≤N t:=(Finset.mem_filter.mp htH).2
        have hPos:0<N t/a:=Nat.div_pos hN ha
        have h₁:=Nat.pow_log_le_self 2 hPos.ne'
        have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (N t/a)
        change f t=j at hj
        change 2^(f t)≤N t/a at h₁
        change N t/a<2^(f t+1) at h₂
        rw [hj] at h₁ h₂
        have H₁:= (Nat.le_div_iff_mul_le ha).mp h₁
        have H₂:= (Nat.div_lt_iff_lt_mul ha).mp h₂
        refine ⟨H₁,?_⟩
        exact H₂.trans_le (by dsimp[k];rw [pow_succ];ring_nf;exact le_rfl)
      have hSub:U⊆T.filter (fun t=>k≤N t):=fun t ht=>Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(hBounds t ht).1⟩
      have hCard:(U.card:ℝ)≤C/(k:ℝ)^3:=
        (by exact_mod_cast Finset.card_le_card hSub : (U.card:ℝ)≤_).trans (hTail k hAk)
      change (∑t∈U,(N t:ℝ))≤_
      calc
        _≤∑t∈U,2*(k:ℝ):=Finset.sum_le_sum (fun t ht=>by exact_mod_cast (hBounds t ht).2.le)
        _=(U.card:ℝ)*(2*(k:ℝ)):=by simp [nsmul_eq_mul,mul_comm]
        _≤(C/(k:ℝ)^3)*(2*(k:ℝ)):=mul_le_mul_of_nonneg_right hCard (by positivity)
        _≤(2*C/(a:ℝ)^2)*((1:ℝ)/2)^j:=by
          have hk:(k:ℝ)=(2:ℝ)^j*a:=by dsimp[k];push_cast;rfl
          rw [hk]
          have he:(C/((2:ℝ)^j*(a:ℝ))^3)*(2*((2:ℝ)^j*a))=
            (2*C/(a:ℝ)^2)*((1:ℝ)/2)^(j*2):=by
            rw [pow_mul,div_pow,one_pow]
            field_simp [ha'.ne'] <;> ring
          rw [he]
          have hP:((1:ℝ)/2)^j≤1:=pow_le_one₀ (by norm_num) (by norm_num)
          have hQ:((1:ℝ)/2)^(j*2)≤((1:ℝ)/2)^j:=by rw [pow_mul,sq];exact mul_le_of_le_one_right (by positivity) hP
          exact mul_le_mul_of_nonneg_left hQ (by positivity)
    calc
      _≤∑j∈J,(2*C/(a:ℝ)^2)*((1:ℝ)/2)^j:=Finset.sum_le_sum hBin
      _=(2*C/(a:ℝ)^2)*(∑j∈J,((1:ℝ)/2)^j):=by rw [Finset.mul_sum]
      _≤(2*C/(a:ℝ)^2)*2:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hs:=((summable_geometric_of_lt_one (r:=((1:ℝ)/2)) (by norm_num) (by norm_num)).sum_le_tsum J
          (fun n _=>by positivity))
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
        norm_num at hs
        exact hs
      _=_:=by ring
  have hL:(∑t∈L,(N t:ℝ))≤(a:ℝ)*T.card:=by
    have H₁:(∑t∈L,(N t:ℝ))≤(L.card:ℝ)*a:=by
      calc
        _≤∑t∈L,(a:ℝ):=Finset.sum_le_sum (fun t ht=>by exact_mod_cast (lt_of_not_ge (Finset.mem_filter.mp ht).2).le)
        _=_:=by simp [nsmul_eq_mul]
    exact (H₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) ha'.le)).trans_eq (mul_comm _ _)
  rw [←Finset.sum_filter_add_sum_filter_not T (fun t=>a≤N t) (fun t=>(N t:ℝ))]
  linarith only [hH,hL]

end
end R532
