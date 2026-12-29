module
public import R532.ActualSPGoodEnum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spDiscard (r:ℕ):ℕ:=if 1000<r then r/100 else 0

theorem spDiscard_lt {r:ℕ}(hr:0<r):spDiscard r<r:=by unfold spDiscard;split <;> omega
theorem spDiscard_small (r:ℕ):100*spDiscard r≤ r:=by unfold spDiscard;split <;> omega
theorem spDiscard_large {r:ℕ}(hr:1000<r):r≤200*spDiscard r:=by simp [spDiscard,hr];omega

def spGreedyPhysicalBlock (N K B:ℕ)(b e:ℕ→ℕ)(i:ℕ):SPPhysicalBlock:=
  let t:=(spGoodLevels N K e).card
  let w:=spGoodWeight N K b e
  let a:=spGreedyPos w B t i
  let r:=spGreedyLen w B t i
  ⟨spGoodEnum N K e a,spGoodEnum N K e (a+spDiscard r),
    spGoodEnum N K e (a+r),B*r/2⟩

theorem spWeightSum_split (w:ℕ→ℕ){a b c:ℕ}(hab:a≤b)(hbc:b≤c):
    spWeightSum w a b+spWeightSum w b c=spWeightSum w a c:=Finset.sum_Ico_consecutive _ hab hbc

/-- Exact actual grouped block with loss only in the short discarded
fine prefix, branches more than enough to support its chosen subblocks. -/
theorem spGreedyPhysicalBlock_spec (N K B:ℕ)(b e:ℕ→ℕ)(i:ℕ)(hB:100≤B)
    (hr:0<spGreedyLen (spGoodWeight N K b e) B (spGoodLevels N K e).card i):
    let t:=(spGoodLevels N K e).card
    let w:=spGoodWeight N K b e
    let a:=spGreedyPos w B t i
    let r:=spGreedyLen w B t i
    let Q:=spGreedyPhysicalBlock N K B b e i
    Q.lower≤ Q.middle∧Q.middle<Q.upper∧Q.upper≤ N∧Q.m≤ Q.exp b∧
    B*r≤2*Q.m+1∧
    100*spWeightSum b Q.lower Q.upper≤ 100*Q.exp b+B*r+100∧
    ∀T:ℕ,K+T*spDiscard r≤ e Q.middle+T*(Q.middle-Q.lower):=by
  dsimp only
  let t:=(spGoodLevels N K e).card
  let w:=spGoodWeight N K b e
  let a:=spGreedyPos w B t i
  let r:=spGreedyLen w B t i
  let q:=spDiscard r
  let Q:=spGreedyPhysicalBlock N K B b e i
  change 0<r at hr
  have hq:q<r:=spDiscard_lt hr
  have hqSmall:100*q≤ r:=spDiscard_small r
  have ha:a≤ t:=spGreedyPos_le w B t i
  have hAR:a+r≤ t:=by
    have H:=spGreedyPos_le w B t (i+1)
    rwa [spGreedyPos_succ] at H
  have hAQ:a+q<t:=by omega
  have hQlow:Q.lower=spGoodEnum N K e a:=rfl
  have hQmid:Q.middle=spGoodEnum N K e (a+q):=rfl
  have hQup:Q.upper=spGoodEnum N K e (a+r):=rfl
  have hQm:Q.m=B*r/2:=rfl
  have h1:Q.lower≤ Q.middle:=by rw [hQlow,hQmid];exact spGoodEnum_mono (by omega) hAQ.le
  have h2:Q.middle<Q.upper:=by rw [hQmid,hQup];exact spGoodEnum_strict (by omega) hAR
  have h3:Q.upper≤ N:=spGoodEnum_le _ _ _ _
  have hTotal:spWeightSum b Q.lower Q.upper=spWeightSum w a (a+r):=by
    rw [hQlow,hQup]
    exact (spGoodWeight_sum (b:=b) (e:=e) (K:=K) (by omega) hAR).symm
  have hTail:spWeightSum b Q.middle Q.upper=spWeightSum w (a+q) (a+r):=by
    rw [hQmid,hQup]
    exact (spGoodWeight_sum (b:=b) (e:=e) (K:=K) (by omega) hAR).symm
  have hG:=spGreedyStep_pos_spec hr
  change B*r≤ spWeightSum w a (a+r)∧(∀s,0<s→ s<r→ spWeightSum w a (a+s)<B*s) at hG
  have hFine:spWeightSum w a (a+q)≤ B*q:=by
    by_cases h:q=0
    · simp [h,spWeightSum]
    · exact (hG.2 q (by omega) hq).le
  have hSplit:=spWeightSum_split w (a:=a) (b:=a+q) (c:=a+r) (by omega) (by omega)
  have hMul:100*(B*q)≤ B*r:=by
    have H:=Nat.mul_le_mul_left B hqSmall
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  have hBr:100≤ B*r:=by
    have H:=Nat.mul_le_mul_left B (show 1≤ r by omega)
    simpa using hB.trans (by simpa using H)
  have hExp:Q.exp b=spWeightSum w (a+q) (a+r)-1:=by unfold SPPhysicalBlock.exp;rw [hTail]
  change Q.lower≤ Q.middle∧Q.middle<Q.upper∧Q.upper≤ N∧Q.m≤ Q.exp b∧
    B*r≤2*Q.m+1∧100*spWeightSum b Q.lower Q.upper≤ 100*Q.exp b+B*r+100∧
    ∀T:ℕ,K+T*q≤ e Q.middle+T*(Q.middle-Q.lower)
  refine ⟨h1,h2,h3,?_,?_,?_,?_⟩
  · rw [hQm,hExp];omega
  · rw [hQm];omega
  · rw [hTotal,hExp];omega
  · intro T
    have he:K≤ e Q.middle:=by rw [hQmid];exact spGoodEnum_porous hAQ
    have hd:q≤ Q.middle-Q.lower:=by
      rw [hQmid,hQlow]
      have H:=spGoodEnum_gap (N:=N) (K:=K) (e:=e) (a:=a) (b:=a+q) (by omega) hAQ.le
      omega
    exact Nat.add_le_add he (Nat.mul_le_mul_left T hd)

end
end R532
