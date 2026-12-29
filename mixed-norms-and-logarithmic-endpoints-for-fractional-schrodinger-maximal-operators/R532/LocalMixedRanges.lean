module
public import R532.LocalMixedTransfer
public import R532.MixedNecessityAllLocal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- The first logarithm may be nonnegative at the proved diagonal
critical order; any fixed iterated logarithms are admitted only with
a strict power margin. -/
def LocalMixedOrderAllowed (s s₀ γ κ τ:ℝ):Prop:=
  s₀ < s ∨ (s₀=s ∧ 0 ≤ γ ∧ κ=0 ∧ τ=0)

theorem localMixedOrderAllowed_le {s s₀ γ κ τ:ℝ}(h:LocalMixedOrderAllowed s s₀ γ κ τ):s₀ ≤ s:=
  h.elim le_of_lt (fun h=>h.1.le)

theorem localMixedOrderAllowed_pure {s s₀:ℝ}(h:s₀ ≤ s):LocalMixedOrderAllowed s s₀ 0 0 0:=by
  rcases h.lt_or_eq with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,le_rfl,rfl,rfl⟩

/-- Exact separate global finite diagonal inputs used by the local proof.
These are not assertions of the desired local estimate. -/
structure LocalMixedDiagonalInputs (α s γ κ τ:ℝ):Prop where
  small : ∀r:ℝ≥0∞,1 < r → r < 3 → LocalMixedOrderAllowed s (α/2*(1/r).toReal) γ κ τ → LocalMixedDiagonalBound α s γ κ τ r
  cubic : α/6 < s → LocalMixedDiagonalBound α s γ κ τ 3
  large : ∀r:ℝ≥0∞,3 < r → r ≠ ⊤ → LocalMixedOrderAllowed s (α*(1/2-(1/r).toReal)) γ κ τ → LocalMixedDiagonalBound α s γ κ τ r

def LocalMixedWeightedRange (α s γ κ τ:ℝ)(p q:ℝ≥0∞):Prop:=
  (3 < q → LocalMixedOrderAllowed s (α*(1/2-(1/q).toReal)) γ κ τ) ∧
  (q ≤ 3 → p < 3 → LocalMixedOrderAllowed s (α/2*(1/p).toReal) γ κ τ) ∧
  (q ≤ 3 → 3 ≤ p → α/6 < s)

def LocalMixedPureRange (α s:ℝ)(p q:ℝ≥0∞):Prop:=
  (3 < q → α*(1/2-(1/q).toReal) ≤ s) ∧
  (q ≤ 3 → p < 3 → α/2*(1/p).toReal ≤ s) ∧
  (q ≤ 3 → 3 ≤ p → α/6 < s)

theorem localMixedPureRange_weighted {α s:ℝ}{p q:ℝ≥0∞}(h:LocalMixedPureRange α s p q):
    LocalMixedWeightedRange α s 0 0 0 p q:=
  ⟨fun hq=>localMixedOrderAllowed_pure (h.1 hq),fun hq hp=>localMixedOrderAllowed_pure (h.2.1 hq hp),h.2.2⟩

theorem localMixedLargeOrder_pos {α:ℝ}(hα:0 < α){q:ℝ≥0∞}(hq:3 < q)(hqfin:q ≠ ⊤):
    0 < α*(1/2-(1/q).toReal):=by
  have hqR:3 < q.toReal:=by
    have H:=ENNReal.toReal_lt_toReal (by norm_num : (3:ℝ≥0∞) ≠ ⊤) hqfin
    simpa only [ENNReal.toReal_ofNat] using H.mpr hq
  have H:1/q.toReal < 1/3:=one_div_lt_one_div_of_lt (by norm_num) hqR
  rw [ENNReal.toReal_div,ENNReal.toReal_one]
  exact mul_pos hα (by linarith)

theorem localMixedSmallOrder_pos {α:ℝ}(hα:0 < α){p:ℝ≥0∞}(hp:1 < p)(hp3:p < 3):
    0 < α/2*(1/p).toReal:=by
  have hpfin:p ≠ ⊤:=(hp3.trans (by norm_num)).ne
  have hpR:0 < p.toReal:=ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpfin
  rw [ENNReal.toReal_div,ENNReal.toReal_one]
  positivity

theorem localMixed_weightedRange_pos {α s γ κ τ:ℝ}(hα:0 < α)
    {p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)(h:LocalMixedWeightedRange α s γ κ τ p q):
    0 < s:=by
  have hp:1 < p:=hq.trans_lt hqp
  have hqfin:q ≠ ⊤:=(hqp.trans_le le_top).ne
  by_cases hq3:3 < q
  · exact (localMixedLargeOrder_pos hα hq3 hqfin).trans_le (localMixedOrderAllowed_le (h.1 hq3))
  · have Hq:q ≤ 3:=le_of_not_gt hq3
    by_cases hp3:p < 3
    · exact (localMixedSmallOrder_pos hα hp hp3).trans_le (localMixedOrderAllowed_le (h.2.1 Hq hp3))
    · exact (show 0 < α/6 by positivity).trans (h.2.2 Hq (le_of_not_gt hp3))

/-- Exact three local branches in the published §4 proof for q < p.
The near exponent is q when q>3, three in the strict cubic range,
and p when p < 3; the far estimate preserves the original weighted
operator and includes p=∞. -/
theorem actualMixed_local_weighted_sufficiency_of_diagonal
    {α s γ κ τ:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hDiag:LocalMixedDiagonalInputs α s γ κ τ)(hRange:LocalMixedWeightedRange α s γ κ τ p q):
    LocalMixedStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U:=by
  have hp:1 < p:=hq.trans_lt hqp
  have hqfin:q ≠ ⊤:=(hqp.trans_le le_top).ne
  have hs:=localMixed_weightedRange_pos hα hq hqp hRange
  have H:LocalMixedStrongBound α s γ κ τ p q U:=by
    by_cases hq3:3 < q
    · exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq le_rfl hqp.le hqfin hU hUb
        (hDiag.large q hq3 hqfin (hRange.1 hq3))
    · have Hq:q ≤ 3:=le_of_not_gt hq3
      by_cases hp3:p < 3
      · have hpfin:p ≠ ⊤:=(hp3.trans (by norm_num)).ne
        exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq hqp.le le_rfl hpfin hU hUb
          (hDiag.small p hp hp3 (hRange.2.1 Hq hp3))
      · have Hp:3 ≤ p:=le_of_not_gt hp3
        exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq Hq Hp (by norm_num) hU hUb
          (hDiag.cubic (hRange.2.2 Hq Hp))
  exact ⟨H,localMixed_weak_of_strong hq hqfin H⟩

theorem actualMixed_local_pure_sufficiency_of_diagonal
    {α s:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hDiag:LocalMixedDiagonalInputs α s 0 0 0)(hRange:LocalMixedPureRange α s p q):
    LocalMixedStrongBound α s 0 0 0 p q U ∧ actualMixedWeakBound α s 0 0 0 p q U:=
  actualMixed_local_weighted_sufficiency_of_diagonal hα hα1 hq hqp hU hUb hDiag
    (localMixedPureRange_weighted hRange)

theorem actualMixed_local_pure_weak_iff_of_diagonal
    {α s:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)(hUb:Bornology.IsBounded U)
    (hDiag:LocalMixedDiagonalInputs α s 0 0 0):
    actualMixedWeakBound α s 0 0 0 p q U ↔ LocalMixedPureRange α s p q:=
  ⟨actualMixed_q_lt_p_local_all_necessary hα hα1 hq hqp hU hUn,
    fun h=>(actualMixed_local_pure_sufficiency_of_diagonal hα hα1 hq hqp hU.measurableSet hUb hDiag h).2⟩

/-- A strict power margin admits every fixed logarithmic triple,
including bounded input and q=1, through the same near/far proof. -/
theorem actualMixed_local_strictLog_sufficiency_of_diagonal
    {α s γ κ τ:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hDiag:LocalMixedDiagonalInputs α s γ κ τ)
    (hRange:(3 < q → α*(1/2-(1/q).toReal) < s) ∧
      (q ≤ 3 → p < 3 → α/2*(1/p).toReal < s) ∧ (q ≤ 3 → 3 ≤ p → α/6 < s)):
    LocalMixedStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U:=
  actualMixed_local_weighted_sufficiency_of_diagonal hα hα1 hq hqp hU hUb hDiag
    ⟨fun hq=>Or.inl (hRange.1 hq),fun hq hp=>Or.inl (hRange.2.1 hq hp),hRange.2.2⟩

theorem actualMixed_local_large_q_log_iff_of_diagonal {α s γ:ℝ}(hα:0 < α)(hα1:α < 1)
    {p q:ℝ≥0∞}(hq:3 < q)(hqp:q < p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hUb:Bornology.IsBounded U)(hDiag:LocalMixedDiagonalInputs α s γ 0 0):
    actualMixedWeakBound α s γ 0 0 p q U ↔
      (α*(1/2-(1/q).toReal) ≤ s ∧ (s=α*(1/2-(1/q).toReal) → 0 ≤ γ)):=by
  refine ⟨actualMixed_q_lt_p_local_necessary hα hα1 hq hqp hU hUn,?_⟩
  intro h
  have hRange:LocalMixedWeightedRange α s γ 0 0 p q:=by
    refine ⟨fun _=>?_,fun hq' _=>False.elim (not_lt_of_ge hq' hq),fun hq' _=>False.elim (not_lt_of_ge hq' hq)⟩
    rcases h.1.lt_or_eq with h'|h'
    · exact Or.inl h'
    · exact Or.inr ⟨h',h.2 h'.symm,rfl,rfl⟩
  exact (actualMixed_local_weighted_sufficiency_of_diagonal hα hα1
    ((by norm_num : (1:ℝ≥0∞) ≤ 3).trans hq.le) hqp hU.measurableSet hUb hDiag hRange).2

end
end R532
