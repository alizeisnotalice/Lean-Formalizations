module
public import R532.ActualMainSingularClassify
public import R532.ActualMainTimeSupremum
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_mixed_below_failure {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p)(hs:s<actualMixedCriticalOrder α p q)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ¬actualMixedWeakBound α s γ κ τ p q U:=fun H=>hs.not_ge (actualMixed_necessary_power hα hα1 hp hU hne H)

theorem actualMain_mixed_one_output_pure {α:ℝ}(hα:0<α)(hα1:α<1)
    {q:ℝ≥0∞}(hq:1<q)(hqt:q≠⊤){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    actualMixedWeakBound α (actualMixedCriticalOrder α 1 q) 0 0 0 1 q univ ∧
      ¬mainPaperStrongBound α (actualMixedCriticalOrder α 1 q) 0 0 0 1 q U:=by
  refine ⟨((actualMain_singular_output_finite hα hα1 hq hqt isOpen_univ univ_nonempty).2).mpr le_rfl,?_⟩
  intro H
  exact (not_lt_of_ge ENNReal.toReal_nonneg) (((actualMain_singular_output_finite hα hα1 hq hqt hU hne).1).mp H)

theorem actualMain_mixed_critical_bad {α:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p)(hBad:(p=1∧q=1)∨(p=3∧q=3)∨q=⊤)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ¬actualMixedWeakBound α (actualMixedCriticalOrder α p q) 0 0 0 p q U:=by
  rcases hBad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|rfl
  · exact (actualMain_singular_both_one hα hα1 hU hne).2.1 le_rfl
  · exact actualMain_cubic_critical_log_failure hα hα1 le_rfl hU hne
  · rcases hp.eq_or_lt with rfl|hp'
    · intro H
      have hh: (1:ℝ)<0 := ((actualMain_singular_both_infty hα hU hne).2).mp H
      linarith
    · intro H
      exact (not_lt_of_ge ENNReal.toReal_nonneg)
        (((actualMain_singular_input_infty hα hα1 hp' hU hne).2).mp H)

theorem actualMain_mixed_crossing {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      actualLorentzPower volume (fun x=>((actualEndpointMaximal α
        (actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal (2*p/(p-1)))) 0 0 0 g x).toReal:ℂ)) p
        ≤K*(∫⁻x,‖g x‖ₑ^p):=by
  rw [actualMain_crossing_order hα hp hp3]
  exact actualCrossing_full_lorentz hα hα1 hp hp3

theorem actualMain_local_q_lt_p {α s:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α){p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U):
    (mainPaperStrongBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q)∧
      (actualMixedWeakBound α s 0 0 0 p q U↔LocalMixedPureRange α s p q):=
  actualMixed_local_pure_iff_of_pureDiagonal hα hα1 hq hqp hU hne hUb (actualMain_local_pure_diagonal hα hα1 hLarge)

theorem actualMain_local_q_lt_p_log {α γ:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α){p q:ℝ≥0∞}(hq:3<q)(hqp:q<p)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)(hUb:Bornology.IsBounded U):
    (mainPaperStrongBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤γ)∧
      (actualMixedWeakBound α (α*(1/2-(1/q).toReal)) γ 0 0 p q U↔0≤γ):=by
  have H:=actualMixed_local_large_q_log_iff_of_pureDiagonal_and_log actualMain_local_positive_log
    hα hα1 (γ:=γ) (s:=α*(1/2-(1/q).toReal)) hq hqp hU hne hUb (actualMain_local_pure_diagonal hα hα1 hLarge)
  simpa using H

end
end R532
