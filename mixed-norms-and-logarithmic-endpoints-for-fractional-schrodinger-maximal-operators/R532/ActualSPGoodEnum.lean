module
public import R532.ActualSPAmpEffectiveFinal
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spGoodEnum (N K:ℕ)(e:ℕ→ℕ)(i:ℕ):ℕ:=
  if h:i<(spGoodLevels N K e).card then
    (spGoodLevels N K e).orderEmbOfFin rfl ⟨i,h⟩ else N

theorem spGoodEnum_mem {N K:ℕ}{e:ℕ→ℕ}{i:ℕ}(hi:i<(spGoodLevels N K e).card):
    spGoodEnum N K e i∈spGoodLevels N K e:=by simp [spGoodEnum,hi,Finset.orderEmbOfFin_mem]

theorem spGoodEnum_end (N K:ℕ)(e:ℕ→ℕ):
    spGoodEnum N K e (spGoodLevels N K e).card=N:=by simp [spGoodEnum]

theorem spGoodEnum_le (N K:ℕ)(e:ℕ→ℕ)(i:ℕ):spGoodEnum N K e i≤ N:=by
  by_cases hi:i<(spGoodLevels N K e).card
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp (spGoodEnum_mem hi)).1).le
  · simp [spGoodEnum,hi]

theorem spGoodEnum_strict {N K:ℕ}{e:ℕ→ℕ}{a b:ℕ}
    (hab:a<b)(hb:b≤ (spGoodLevels N K e).card):
    spGoodEnum N K e a<spGoodEnum N K e b:=by
  have ha:a<(spGoodLevels N K e).card:=hab.trans_le hb
  by_cases hb':b<(spGoodLevels N K e).card
  · simp only [spGoodEnum,dif_pos ha,dif_pos hb']
    exact ((spGoodLevels N K e).orderEmbOfFin rfl).strictMono hab
  · have he:b=(spGoodLevels N K e).card:=by omega
    rw [he,spGoodEnum_end]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (spGoodEnum_mem ha)).1

theorem spGoodEnum_mono {N K:ℕ}{e:ℕ→ℕ}{a b:ℕ}
    (hab:a≤b)(hb:b≤ (spGoodLevels N K e).card):
    spGoodEnum N K e a≤ spGoodEnum N K e b:=by
  rcases eq_or_lt_of_le hab with he|he
  · rw [he]
  · exact (spGoodEnum_strict he hb).le

theorem spGoodEnum_gap {N K:ℕ}{e:ℕ→ℕ}{a b:ℕ}
    (hab:a≤b)(hb:b≤ (spGoodLevels N K e).card):
    b-a≤ spGoodEnum N K e b-spGoodEnum N K e a:=by
  induction b with
  |zero=>simp
  |succ b ih=>
    by_cases he:a=b+1
    · rw [he,Nat.sub_self,Nat.sub_self]
    · have Hab:a≤b:=by omega
      have H:=ih Hab (by omega)
      have H1:=spGoodEnum_strict (N:=N) (K:=K) (e:=e) (show b<b+1 by omega) hb
      have H2:=spGoodEnum_mono (N:=N) (K:=K) (e:=e) Hab (by omega)
      omega

theorem spGoodEnum_porous {N K:ℕ}{e:ℕ→ℕ}{i:ℕ}(hi:i<(spGoodLevels N K e).card):
    K≤ e (spGoodEnum N K e i):=(Finset.mem_filter.mp (spGoodEnum_mem hi)).2

def spGoodWeight (N K:ℕ)(b e:ℕ→ℕ)(i:ℕ):ℕ:=
  spWeightSum b (spGoodEnum N K e i) (spGoodEnum N K e (i+1))

/-- Grouped exponents account exactly for all original intermediate
levels, including the levels that were not selected as porous. -/
theorem spGoodWeight_sum {N K:ℕ}{b e:ℕ→ℕ}{a d:ℕ}
    (had:a≤d)(hd:d≤ (spGoodLevels N K e).card):
    spWeightSum (spGoodWeight N K b e) a d=
      spWeightSum b (spGoodEnum N K e a) (spGoodEnum N K e d):=by
  induction d with
  |zero=>
    have he:a=0:=by omega
    subst a
    simp [spWeightSum]
  |succ d ih=>
    by_cases he:a=d+1
    · rw [he];simp [spWeightSum]
    · have hAd:a≤d:=by omega
      have H:=ih hAd (by omega)
      unfold spWeightSum at H ⊢
      rw [Finset.sum_Ico_succ_top hAd,H]
      change (∑i∈Finset.Ico (spGoodEnum N K e a) (spGoodEnum N K e d),b i)+
        (∑i∈Finset.Ico (spGoodEnum N K e d) (spGoodEnum N K e (d+1)),b i)=_
      exact Finset.sum_Ico_consecutive _ (spGoodEnum_mono hAd (by omega)) (spGoodEnum_mono (by omega) hd)

end
end R532
