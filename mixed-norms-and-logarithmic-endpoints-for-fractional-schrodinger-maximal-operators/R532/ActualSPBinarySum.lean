module
public import R532.ActualSPBinaryLeaf
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spThresholdPath (x:ℕ→ℕ)(u:ℕ)(k:ℕ):Bool:=decide (u<x k)
def spBinarySum {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}(L:SPBinaryLeaf T N S b e)(x:ℕ→ℕ):ℝ:=
  ∑u∈Finset.range (2^T),(L.leaf (spThresholdPath x u):ℝ)

theorem spThreshold_only {x y:ℕ→ℕ}{j u:ℕ}(hSame:∀k≠j,x k=y k)
    (h:¬(x j≤ u∧u<y j))(hOrder:x j≤ y j):
    spThresholdPath x u=spThresholdPath y u:=by
  funext k
  by_cases hk:k=j
  · subst k
    unfold spThresholdPath
    congr 1
    apply propext
    omega
  · simp only [spThresholdPath,hSame k hk]

/-- Signed one-digit sensitivity for the actual M-fold leaf sum.
Only exactly the rows with threshold index between the two
digits change; those rows obey the witnessed signed tree gap. -/
theorem spBinarySum_digit {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e){x y:ℕ→ℕ}{j:ℕ}(hj:j<N)(hb:0<b j)
    (hSame:∀k≠j,x k=y k)(hOrder:x j≤ y j)(hCap:y j≤2^T):
    3*(2:ℝ)^(e j)*(2^T:ℝ)^j*((y j-x j:ℕ):ℝ)≤ spBinarySum L y-spBinarySum L x∧
    spBinarySum L y-spBinarySum L x≤ 9*(2:ℝ)^(e j)*(2^T:ℝ)^j*((y j-x j:ℕ):ℝ):=by
  let I:=Finset.Ico (x j) (y j)
  let F(u:ℕ):ℝ:=(L.leaf (spThresholdPath y u):ℝ)-(L.leaf (spThresholdPath x u):ℝ)
  have hI:I⊆Finset.range (2^T):=by
    intro u hu
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hu).2.trans_le hCap)
  have hSum:spBinarySum L y-spBinarySum L x=∑u∈I,F u:=by
    unfold spBinarySum
    rw [←Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset hI
    intro u hu hn
    have he:=spThreshold_only (u:=u) hSame (fun h=>hn (Finset.mem_Ico.mpr h)) hOrder
    simp [F,he]
  have hBounds(u:ℕ)(hu:u∈I):
      3*(2:ℝ)^(e j)*(2^T:ℝ)^j≤ F u∧F u≤ 9*(2:ℝ)^(e j)*(2^T:ℝ)^j:=by
    obtain ⟨h1,h2⟩:=Finset.mem_Ico.mp hu
    exact L.signed _ _ j hj hb (fun k hkj _=>by simp [spThresholdPath,hSame k hkj.ne'])
      (by simp [spThresholdPath,not_lt_of_ge h1]) (by simp [spThresholdPath,h2])
  rw [hSum]
  have hCard:I.card=y j-x j:=Nat.card_Ico _ _
  constructor
  · calc
      _=∑_u∈I,3*(2:ℝ)^(e j)*(2^T:ℝ)^j:=by simp [hCard,mul_comm]
      _≤ _:=Finset.sum_le_sum (fun u hu=>(hBounds u hu).1)
  · calc
      _≤ ∑_u∈I,9*(2:ℝ)^(e j)*(2^T:ℝ)^j:=Finset.sum_le_sum (fun u hu=>(hBounds u hu).2)
      _=_:=by simp [hCard,mul_comm]

/-- Swapping the two digits gives the same absolute upper bound;
a changed digit also has a definite separation. -/
theorem spBinarySum_digit_abs {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e){x y:ℕ→ℕ}{j:ℕ}(hj:j<N)(hb:0<b j)
    (hSame:∀k≠j,x k=y k)(hx:x j≤2^T)(hy:y j≤2^T):
    3*(2:ℝ)^(e j)*(2^T:ℝ)^j*|(y j:ℝ)-(x j:ℝ)| ≤ |spBinarySum L y-spBinarySum L x|∧
    |spBinarySum L y-spBinarySum L x| ≤ 9*(2:ℝ)^(e j)*(2^T:ℝ)^j*|(y j:ℝ)-(x j:ℝ)|:=by
  rcases le_total (x j) (y j) with h|h
  · obtain ⟨h1,h2⟩:=spBinarySum_digit L hj hb hSame h hy
    rw [Nat.cast_sub h] at h1 h2
    have hd:0≤ (y j:ℝ)-(x j:ℝ):=sub_nonneg.mpr (by exact_mod_cast h)
    have H:0≤ spBinarySum L y-spBinarySum L x:=(by positivity :0≤3*(2:ℝ)^(e j)*(2^T:ℝ)^j*((y j:ℝ)-(x j:ℝ))).trans h1
    rw [abs_of_nonneg H,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact ⟨h1,h2⟩
  · obtain ⟨h1,h2⟩:=spBinarySum_digit L hj hb (fun k hk=>(hSame k hk).symm) h hx
    rw [Nat.cast_sub h] at h1 h2
    have hd:0≤ (x j:ℝ)-(y j:ℝ):=sub_nonneg.mpr (by exact_mod_cast h)
    have H:0≤ spBinarySum L x-spBinarySum L y:=(by positivity :0≤3*(2:ℝ)^(e j)*(2^T:ℝ)^j*((x j:ℝ)-(y j:ℝ))).trans h1
    rw [abs_sub_comm (spBinarySum L y),abs_sub_comm (y j:ℝ),abs_of_nonneg H,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact ⟨h1,h2⟩

end
end R532
