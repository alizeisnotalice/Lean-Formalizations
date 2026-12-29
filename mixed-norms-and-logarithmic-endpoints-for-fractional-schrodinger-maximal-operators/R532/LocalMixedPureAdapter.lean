module
public import R532.LocalMixedRanges
public import R532.Gliding.MainSingularSmoothing

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Minimal pure-power diagonal family: the exact finite critical
orders p < 3 and p>3, and the actual strict cubic range. -/
structure LocalMixedPureDiagonalFamily (α:ℝ):Prop where
  small : ∀r:ℝ≥0∞,1 < r → r < 3 → LocalMixedDiagonalBound α (α/2*(1/r).toReal) 0 0 0 r
  cubic : ∀s:ℝ,α/6 < s → LocalMixedDiagonalBound α s 0 0 0 3
  large : ∀r:ℝ≥0∞,3 < r → r ≠ ⊤ → LocalMixedDiagonalBound α (α*(1/2-(1/r).toReal)) 0 0 0 r

/-- Explicit remaining critical nonnegative-log transfer, independent of
the local geometry. The strict power transfer below is already genuine. -/
def LocalMixedPositiveLogInput:Prop:=
  ∀{α s γ:ℝ}{r:ℝ≥0∞},1 ≤ r → 0 ≤ γ → LocalMixedDiagonalBound α s 0 0 0 r → LocalMixedDiagonalBound α s γ 0 0 r

theorem localMixed_strong_eq_paper (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):
    LocalMixedStrongBound α s γ κ τ p q U↔mainPaperStrongBound α s γ κ τ p q U:=Iff.rfl

theorem localMixed_diag_eq_paper (α s γ κ τ:ℝ)(r:ℝ≥0∞):
    LocalMixedDiagonalBound α s γ κ τ r↔mainPaperStrongBound α s γ κ τ r r univ:=by
  unfold LocalMixedDiagonalBound mainPaperStrongBound
  rw [Measure.restrict_univ]

theorem localMixed_diagonal_strict_smooth {α s₀ s:ℝ}(h:s₀ < s){r:ℝ≥0∞}(hr:1 ≤ r)
    (γ κ τ:ℝ)(hB:LocalMixedDiagonalBound α s₀ 0 0 0 r):
    LocalMixedDiagonalBound α s γ κ τ r:=by
  apply (localMixed_diag_eq_paper _ _ _ _ _ _).mpr
  exact mainPaperStrongBound_transfer h hr ((localMixed_diag_eq_paper _ _ _ _ _ _).mp hB)

theorem localMixed_diagonal_pure_mono {α s₀ s:ℝ}(h:s₀ ≤ s){r:ℝ≥0∞}(hr:1 ≤ r)
    (hB:LocalMixedDiagonalBound α s₀ 0 0 0 r):
    LocalMixedDiagonalBound α s 0 0 0 r:=by
  rcases h.lt_or_eq with h|rfl
  · exact localMixed_diagonal_strict_smooth h hr 0 0 0 hB
  · exact hB

theorem localMixed_diagInputs_pure {α s:ℝ}(hPure:LocalMixedPureDiagonalFamily α):
    LocalMixedDiagonalInputs α s 0 0 0:=by
  constructor
  · intro r hr hr3 hS
    exact localMixed_diagonal_pure_mono (localMixedOrderAllowed_le hS) hr.le (hPure.small r hr hr3)
  · exact hPure.cubic s
  · intro r hr hrfin hS
    exact localMixed_diagonal_pure_mono (localMixedOrderAllowed_le hS) ((by norm_num : (1:ℝ≥0∞) ≤ 3).trans hr.le) (hPure.large r hr hrfin)

theorem localMixed_diagonal_allowed_of_pure (hLog:LocalMixedPositiveLogInput)
    {α s s₀ γ κ τ:ℝ}{r:ℝ≥0∞}(hr:1 ≤ r)(h:LocalMixedOrderAllowed s s₀ γ κ τ)
    (hPure:LocalMixedDiagonalBound α s₀ 0 0 0 r):
    LocalMixedDiagonalBound α s γ κ τ r:=by
  rcases h with h|⟨rfl,hγ,rfl,rfl⟩
  · exact localMixed_diagonal_strict_smooth h hr γ κ τ hPure
  · exact hLog hr hγ hPure

theorem localMixed_cubic_strict_of_pure {α s:ℝ}(hs:α/6 < s)(γ κ τ:ℝ)
    (hPure:LocalMixedPureDiagonalFamily α):LocalMixedDiagonalBound α s γ κ τ 3:=by
  let s₀:ℝ:=(α/6+s)/2
  have h1:α/6 < s₀:=by unfold s₀;linarith
  have h2:s₀ < s:=by unfold s₀;linarith
  exact localMixed_diagonal_strict_smooth h2 (by norm_num) γ κ τ (hPure.cubic s₀ h1)

theorem localMixed_diagInputs_of_pure_and_log (hLog:LocalMixedPositiveLogInput)
    {α s γ κ τ:ℝ}(hPure:LocalMixedPureDiagonalFamily α):LocalMixedDiagonalInputs α s γ κ τ:=by
  constructor
  · intro r hr hr3 hS
    exact localMixed_diagonal_allowed_of_pure hLog hr.le hS (hPure.small r hr hr3)
  · intro hs
    exact localMixed_cubic_strict_of_pure hs γ κ τ hPure
  · intro r hr hrfin hS
    exact localMixed_diagonal_allowed_of_pure hLog ((by norm_num : (1:ℝ≥0∞) ≤ 3).trans hr.le) hS (hPure.large r hr hrfin)

/-- All pure local ranges with only the prior global pure diagonal family
as input, not the requested conclusion. -/
theorem actualMixed_local_pure_sufficiency_of_pureDiagonal
    {α s:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hPure:LocalMixedPureDiagonalFamily α)(hRange:LocalMixedPureRange α s p q):
    mainPaperStrongBound α s 0 0 0 p q U ∧ actualMixedWeakBound α s 0 0 0 p q U:=
  actualMixed_local_pure_sufficiency_of_diagonal hα hα1 hq hqp hU hUb (localMixed_diagInputs_pure hPure) hRange

theorem actualMixed_local_pure_iff_of_pureDiagonal
    {α s:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)(hUb:Bornology.IsBounded U)
    (hPure:LocalMixedPureDiagonalFamily α):
    (mainPaperStrongBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q) ∧
    (actualMixedWeakBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q):=by
  have hW:=actualMixed_local_pure_weak_iff_of_diagonal (s:=s) hα hα1 hq hqp hU hUn hUb (localMixed_diagInputs_pure hPure)
  have hqfin:q ≠ ⊤:=(hqp.trans_le le_top).ne
  refine ⟨⟨fun h=>hW.mp (localMixed_weak_of_strong hq hqfin h),fun h=>?_⟩,hW⟩
  exact (actualMixed_local_pure_sufficiency_of_pureDiagonal hα hα1 hq hqp hU.measurableSet hUb hPure h).1

/-- Strict margins need no conjectured critical-log smoothing; the
actual negative-order multiplier theorem shifts the pure diagonal
to every fixed logarithmic triple. -/
theorem actualMixed_local_strictLog_of_pureDiagonal
    {α s γ κ τ:ℝ}(hα:0 < α)(hα1:α < 1){p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hPure:LocalMixedPureDiagonalFamily α)
    (hRange:(3 < q → α*(1/2-(1/q).toReal) < s) ∧
      (q ≤ 3 → p < 3 → α/2*(1/p).toReal < s) ∧ (q ≤ 3 → 3 ≤ p → α/6 < s)):
    mainPaperStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U:=by
  have hp:1 < p:=hq.trans_lt hqp
  have hqfin:q ≠ ⊤:=(hqp.trans_le le_top).ne
  have hR:LocalMixedWeightedRange α s γ κ τ p q:=
    ⟨fun hq=>Or.inl (hRange.1 hq),fun hq hp=>Or.inl (hRange.2.1 hq hp),hRange.2.2⟩
  have hs:=localMixed_weightedRange_pos hα hq hqp hR
  have H:LocalMixedStrongBound α s γ κ τ p q U:=by
    by_cases hq3:3 < q
    · have HB:=localMixed_diagonal_strict_smooth (hRange.1 hq3) hq γ κ τ (hPure.large q hq3 hqfin)
      exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq le_rfl hqp.le hqfin hU hUb HB
    · have Hq:q ≤ 3:=le_of_not_gt hq3
      by_cases hp3:p < 3
      · have hpfin:p ≠ ⊤:=(hp3.trans (by norm_num)).ne
        have HB:=localMixed_diagonal_strict_smooth (hRange.2.1 Hq hp3) hp.le γ κ τ (hPure.small p hp hp3)
        exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq hqp.le le_rfl hpfin hU hUb HB
      · have Hp:3 ≤ p:=le_of_not_gt hp3
        exact localMixed_strong_of_diagonal hα hα1 hs γ κ τ hp hq Hq Hp (by norm_num) hU hUb
          (localMixed_cubic_strict_of_pure (hRange.2.2 Hq Hp) γ κ τ hPure)
  exact ⟨H,localMixed_weak_of_strong hq hqfin H⟩

theorem actualMixed_local_weighted_of_pureDiagonal_and_log
    (hLog:LocalMixedPositiveLogInput){α s γ κ τ:ℝ}(hα:0 < α)(hα1:α < 1)
    {p q:ℝ≥0∞}(hq:1 ≤ q)(hqp:q < p){U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hPure:LocalMixedPureDiagonalFamily α)(hRange:LocalMixedWeightedRange α s γ κ τ p q):
    mainPaperStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U:=
  actualMixed_local_weighted_sufficiency_of_diagonal hα hα1 hq hqp hU hUb
    (localMixed_diagInputs_of_pure_and_log hLog hPure) hRange

theorem actualMixed_local_large_q_log_iff_of_pureDiagonal_and_log
    (hLog:LocalMixedPositiveLogInput){α s γ:ℝ}(hα:0 < α)(hα1:α < 1)
    {p q:ℝ≥0∞}(hq:3 < q)(hqp:q < p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hUb:Bornology.IsBounded U)(hPure:LocalMixedPureDiagonalFamily α):
    (mainPaperStrongBound α s γ 0 0 p q U↔
      (α*(1/2-(1/q).toReal) ≤ s ∧ (s=α*(1/2-(1/q).toReal) → 0 ≤ γ))) ∧
    (actualMixedWeakBound α s γ 0 0 p q U↔
      (α*(1/2-(1/q).toReal) ≤ s ∧ (s=α*(1/2-(1/q).toReal) → 0 ≤ γ))) :=by
  have hDiag:=localMixed_diagInputs_of_pure_and_log hLog (s:=s) (γ:=γ) (κ:=0) (τ:=0) hPure
  have hW:=actualMixed_local_large_q_log_iff_of_diagonal hα hα1 hq hqp hU hUn hUb hDiag
  have hq1:1 ≤ q:=(by norm_num: (1:ℝ≥0∞) ≤ 3).trans hq.le
  have hqfin:q ≠ ⊤:=(hqp.trans_le le_top).ne
  refine ⟨⟨fun h=>hW.mp (localMixed_weak_of_strong hq1 hqfin h),fun h=>?_⟩,hW⟩
  have hRange:LocalMixedWeightedRange α s γ 0 0 p q:=by
    refine ⟨fun _=>?_,fun hq' _=>False.elim (not_lt_of_ge hq' hq),fun hq' _=>False.elim (not_lt_of_ge hq' hq)⟩
    rcases h.1.lt_or_eq with hv|hv
    · exact Or.inl hv
    · exact Or.inr ⟨hv,h.2 hv.symm,rfl,rfl⟩
  exact (actualMixed_local_weighted_sufficiency_of_diagonal hα hα1 hq1 hqp hU.measurableSet hUb hDiag hRange).1

end
end R532
