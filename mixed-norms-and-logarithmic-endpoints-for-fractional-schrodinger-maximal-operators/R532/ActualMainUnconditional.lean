module
public import R532.ActualMainMixedLiteral
public import R532.ActualMainRatesInterior
public import R532.ActualMainWeakDistribution
public import R532.ZeroTTSobolevLiteral
public import R532.LargeDiagonalCriticalEndpoint
public import R532.ActualOtherEdgeEndpoint
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_largeDiagonal_actual {α:ℝ}(hα:0<α)(hα1:α<1):ActualMainLargeDiagonal α:=by
  intro p hp
  exact largeDiagonalCritical_strong hα hα1 hp

theorem actualMain_quadraticEdge_actual:ZeroTTQuadraticEdgeInput:=by
  intro α r hα hα1 hr hr2
  exact otherEdge_strong hα hα1 hr hr2

theorem actualMain_zeroRegion_actual {α:ℝ}(hα:0<α)(hα1:α<1):ActualMainZeroRegion α:=by
  intro p q hp hp2 hq
  have H:=actual_zeroTime_region_at_critical_of_quadraticEdge actualMain_quadraticEdge_actual hα hα1 hp hp2 hq
  rw [zeroTT_actualMixedCriticalOrder hα hp hp2 hq] at H
  exact H

theorem actualMain_all_strict_actual {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p)(hpq:p≤q)(hs:actualMixedCriticalOrder α p q<s):
    mainPaperStrongBound α s γ κ τ p q univ:=
  actualMain_all_strict hα hα1 (actualMain_largeDiagonal_actual hα hα1) (actualMain_zeroRegion_actual hα hα1) hp hpq hs

theorem actualMain_nonsingular_critical_strong_actual {α:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤q)(hq:q≠⊤)(hNon:¬(p=3∧q=3)):
    mainPaperStrongBound α (actualMixedCriticalOrder α p q) 0 0 0 p q univ:=
  actualMain_nonsingular_critical_strong hα hα1 (actualMain_largeDiagonal_actual hα hα1) (actualMain_zeroRegion_actual hα hα1) hp hpq hq hNon

theorem actualMain_nonsingular_critical_log_actual {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤q)(hq:q≠⊤)(hNon:¬(p=3∧q=3))
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤γ):=
  actualMain_nonsingular_critical_log hα hα1 (actualMain_largeDiagonal_actual hα hα1) (actualMain_zeroRegion_actual hα hα1) hp hpq hq hNon hU hne

theorem actualMain_local_q_lt_p_actual {α s:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U):
    (mainPaperStrongBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q)∧
      (actualMixedWeakBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q):=
  actualMain_local_q_lt_p hα hα1 (actualMain_largeDiagonal_actual hα hα1) hq hqp hU hne hUb

theorem actualMain_local_q_lt_p_log_actual {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:3<q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U):
    (mainPaperStrongBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤γ)∧
      (actualMixedWeakBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤γ):=
  actualMain_local_q_lt_p_log hα hα1 (actualMain_largeDiagonal_actual hα hα1) hq hqp hU hne hUb

theorem actualMain_local_strictLog_actual {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p){U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hRange:(3<q→α*(1/2-(1/q).toReal)<s)∧
      (q≤3→p<3→α/2*(1/p).toReal<s)∧(q≤3→3≤p→α/6<s)):
    mainPaperStrongBound α s γ κ τ p q U ∧ actualMixedWeakBound α s γ κ τ p q U:=
  actualMixed_local_strictLog_of_pureDiagonal hα hα1 hq hqp hU hUb (actualMain_local_pure_diagonal hα hα1 (actualMain_largeDiagonal_actual hα hα1)) hRange

theorem actualMain_rates_interior_actual {α p q s γ:ℝ}
    (hα:0<α)(hα1:α<1)(hp:1<p)(hpq:p≤q)
    (hRange:actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)<s ∨
      s=actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)∧(p,q)≠(3,3)∧0≤γ):
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)≤ shortInteriorPositiveOperatorNorm α s γ p q T ∧
      shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T ∧
      shortInteriorOperatorNorm α s γ p q T≤ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T):=
  actualMain_rates_interior_of_diagonal_zero hα hα1 hp hpq (actualMain_largeDiagonal_actual hα hα1) (actualMain_zeroRegion_actual hα hα1) hRange

end
end R532
