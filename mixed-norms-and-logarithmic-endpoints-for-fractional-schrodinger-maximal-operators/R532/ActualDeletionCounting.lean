module
public import R532.ActualTimeBall
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- If indices at least m apart must have logarithmic mass levels
one apart, each unit-level bin contains at most m indices. -/
theorem actual_count_level_windows (s:Finset ℕ)(v:ℕ→ℝ)(m K:ℕ)
    (hv:∀j∈s,0≤v j∧v j<(K:ℝ))
    (hGrow:∀j∈s,∀k∈s,j+m≤k→v j+1≤v k):s.card≤m*K:=by
  let level:=fun j=>Nat.floor (v j)
  have hMap:(s:Set ℕ).MapsTo level (Finset.range K:Set ℕ):=by
    intro j hj
    have h:=hv j hj
    exact Finset.mem_range.mpr ((Nat.floor_lt h.1).2 h.2)
  have hCount(k:ℕ):((s.filter fun j=>level j=k).card)≤m:=by
    let F:=s.filter fun j=>level j=k
    by_cases hF:F.Nonempty
    · let a:=F.min' hF
      have ha:a∈F:=Finset.min'_mem F hF
      have hAs:a∈s:=(Finset.mem_filter.mp ha).1
      have haK:level a=k:=(Finset.mem_filter.mp ha).2
      have hSub:F⊆Finset.Ico a (a+m):=by
        intro j hj
        have hjS:j∈s:=(Finset.mem_filter.mp hj).1
        have hjK:level j=k:=(Finset.mem_filter.mp hj).2
        have hjLo:a≤j:=Finset.min'_le F _ hj
        have hjHi:j<a+m:=by
          by_contra! H
          have h1:=hGrow a hAs j hjS H
          have h2:=Nat.floor_le (hv a hAs).1
          have h3:=Nat.lt_floor_add_one (v j)
          change (level a:ℝ)≤v a at h2
          change v j<(level j:ℝ)+1 at h3
          rw[haK] at h2;rw[hjK] at h3
          linarith
        exact Finset.mem_Ico.mpr ⟨hjLo,hjHi⟩
      exact (Finset.card_le_card hSub).trans_eq (by rw[Nat.card_Ico,Nat.add_sub_cancel_left])
    · have hE:F=∅:=Finset.not_nonempty_iff_eq_empty.mp hF
      change F.card≤m
      simp[hE]
  calc
    s.card=∑k∈Finset.range K,(s.filter fun j=>level j=k).card:=Finset.card_eq_sum_card_fiberwise hMap
    _≤∑ _k∈Finset.range K,m:=Finset.sum_le_sum (fun k _=>hCount k)
    _=m*K:=by simp [Nat.mul_comm]

theorem actual_scale_growth_iterate {a:ℕ→ℝ}{lam:ℝ}(hLam:0≤lam)
    (hStep:∀j,lam*a j≤a (j+1))(j m:ℕ):lam^m*a j≤a (j+m):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw[pow_succ,show j+(m+1)=j+m+1 by omega,show lam^m*lam*a j=lam*(lam^m*a j) by ring]
    exact (mul_le_mul_of_nonneg_left ih hLam).trans (hStep (j+m))

theorem actual_scale_growth_gap {a:ℕ→ℝ}{lam:ℝ}(ha:∀j,0≤a j)(hLam:1≤lam)
    (hStep:∀j,lam*a j≤a (j+1)){j k m:ℕ}(hjk:j+m≤k):lam^m*a j≤a k:=by
  have hN:Monotone a:=monotone_nat_of_le_succ (fun j=>
    (le_mul_of_one_le_left (ha j) hLam).trans (hStep j))
  exact (actual_scale_growth_iterate (zero_le_one.trans hLam) hStep j m).trans (hN hjk)

/-- Pointwise cardinal bound for the actual deletion sets at arbitrary
geometrically increasing time scales. No discretization of ν or T. -/
theorem actual_deletion_count_finite {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν]
    (T:X→ℝ)(x:X)(s:Finset ℕ)(a:ℕ→ℝ)(ha:∀j,0<a j)
    {lam A B δ:ℝ}(hLam:1<lam)(hA:0<A)(hB:0<B)(hδ:0<δ)(hδ1:δ≤1)
    (hStep:∀j,lam*a j≤a (j+1))(m K:ℕ)(hGap:B≤A*lam^m)
    (hK:Real.log (1/δ)/Real.log 2<(K:ℝ)):
    (s.filter fun j=>x∈actualTimeDeleted ν T (A*a j) (B*a j) δ).card≤m*K:=by
  let F:=s.filter fun j=>x∈actualTimeDeleted ν T (A*a j) (B*a j) δ
  let M:=fun j=>actualTimeMass ν T x (B*a j)
  let v:=fun j=>Real.log (M j/δ)/Real.log 2
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hDel(j:ℕ)(hj:j∈F):δ≤M j∧2*actualTimeMass ν T x (A*a j)≤M j:=(Finset.mem_filter.mp hj).2
  have hM(j:ℕ):M j≤1:=actualTimeMass_le_one ν T x (B*a j)
  have hv:∀j∈F,0≤v j∧v j<(K:ℝ):=by
    intro j hj
    have hjM:=hDel j hj
    have hp:0<M j:=hδ.trans_le hjM.1
    have hRat:1≤M j/δ:=(one_le_div hδ).2 hjM.1
    refine ⟨div_nonneg (Real.log_nonneg hRat) hLog.le,?_⟩
    exact (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (hM j) hδ.le)) hLog.le).trans_lt hK
  have hGrow:∀j∈F,∀k∈F,j+m≤k→v j+1≤v k:=by
    intro j hj k hk hjk
    have hRadius:B*a j≤A*a k:=by
      calc
        _≤(A*lam^m)*a j:=mul_le_mul_of_nonneg_right hGap (ha j).le
        _=A*(lam^m*a j):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (actual_scale_growth_gap (fun j=>(ha j).le) hLam.le hStep hjk) hA.le
    have hMass:M j≤actualTimeMass ν T x (A*a k):=actualTimeMass_mono ν T x hRadius
    have hDouble:2*M j≤M k:= (mul_le_mul_of_nonneg_left hMass (by norm_num)).trans (hDel k hk).2
    have hp:0<M j:=hδ.trans_le (hDel j hj).1
    have hq:0<M k:=hδ.trans_le (hDel k hk).1
    have hLogGrow:Real.log ((2*M j)/δ)≤Real.log (M k/δ):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hDouble hδ.le)
    rw[show (2*M j)/δ=2*(M j/δ) by ring,Real.log_mul (by norm_num) (by positivity)] at hLogGrow
    change Real.log (M j/δ)/Real.log 2+1≤Real.log (M k/δ)/Real.log 2
    rw[←div_self hLog.ne',←add_div]
    exact div_le_div_of_nonneg_right (by linarith) hLog.le
  exact actual_count_level_windows F v m K hv hGrow

end
end R532
