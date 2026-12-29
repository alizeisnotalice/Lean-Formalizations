module
public import R532.ActualMainCubicStrict
public import R532.LocalMixedPureAdapter
public import R532.Gliding.MainSingularStrictFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_local_positive_log : LocalMixedPositiveLogInput:=by
  intro α s γ r hr hγ H
  apply (localMixed_diag_eq_paper _ _ _ _ _ _).mpr
  exact actualCriticalLog_strong_transfer hr hγ ((localMixed_diag_eq_paper _ _ _ _ _ _).mp H)

theorem actualMain_local_pure_diagonal {α:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α):LocalMixedPureDiagonalFamily α:=by
  constructor
  · intro r hr hr3
    have hrInf:r≠⊤:=(hr3.trans_le le_top).ne
    let p:=r.toReal
    have hp:1<p:=by simpa using ENNReal.toReal_strict_mono hrInf hr
    have hp3:p<3:=by simpa using ENNReal.toReal_strict_mono (by norm_num: (3:ℝ≥0∞)≠⊤) hr3
    have he:ENNReal.ofReal p=r:=ENNReal.ofReal_toReal hrInf
    have hs:α/2*(1/r).toReal=α/(2*p):=by unfold p;rw [one_div,ENNReal.toReal_inv];ring
    rw [hs,←he]
    exact (localMixed_diag_eq_paper _ _ _ _ _ _).mpr
      (actualMain_paper_of_movingStrong (diagonalCritical_strong_lt_three hα hα1 hp hp3))
  · intro s hs
    apply (localMixed_diag_eq_paper _ _ _ _ _ _).mpr
    simpa using (actualMain_paper_of_movingStrong (actualMain_cubic_strict hα hα1 hs hLarge))
  · intro r hr hrInf
    let p:=r.toReal
    have hp:3<p:=by simpa using ENNReal.toReal_strict_mono hrInf hr
    have he:ENNReal.ofReal p=r:=ENNReal.ofReal_toReal hrInf
    have hs:α*(1/2-(1/r).toReal)=α*(1/2-1/p):=by simp only [p,one_div,ENNReal.toReal_inv]
    rw [hs,←he]
    exact (localMixed_diag_eq_paper _ _ _ _ _ _).mpr (actualMain_paper_of_movingStrong (hLarge p hp))

theorem actualMain_real_exponents {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤q)(hq:q≠⊤):
    ∃a b:ℝ,1<a∧a≤b∧ENNReal.ofReal a=p∧ENNReal.ofReal b=q:=by
  have hpt:p≠⊤:=ne_top_of_le_ne_top hq hpq
  exact ⟨p.toReal,q.toReal,by simpa using ENNReal.toReal_strict_mono hpt hp,
    ENNReal.toReal_mono hq hpq,ENNReal.ofReal_toReal hpt,ENNReal.ofReal_toReal hq⟩

theorem actualMain_nonsingular_critical_strong {α:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤q)(hq:q≠⊤)(hNon:¬(p=3∧q=3)):
    mainPaperStrongBound α (actualMixedCriticalOrder α p q) 0 0 0 p q univ:=by
  obtain ⟨a,b,ha,hab,rfl,rfl⟩:=actualMain_real_exponents hp hpq hq
  have h:¬(a=3∧b=3):=by
    intro h;rcases h with ⟨rfl,rfl⟩
    exact hNon (by norm_num)
  exact actualMain_paper_of_movingStrong
    (actualMain_finite_critical_of_diagonal_zero hα hα1 hLarge hZero ha hab h)

theorem actualMain_nonsingular_critical_log {α γ:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    {p q:ℝ≥0∞}(hp:1<p)(hpq:p≤q)(hq:q≠⊤)(hNon:¬(p=3∧q=3))
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U↔0≤γ):=by
  have HWeak:=actualMixed_necessary_critical_log (γ:=γ) (p:=p) (q:=q) hα hα1 hp.le hU hne
  have HStrong(hγ:0≤γ):mainPaperStrongBound α (actualMixedCriticalOrder α p q) γ 0 0 p q U:=
    mainPaperStrongBound_restrict (subset_univ U)
      (actualCriticalLog_strong_transfer hp.le hγ (actualMain_nonsingular_critical_strong hα hα1 hLarge hZero hp hpq hq hNon))
  refine ⟨⟨fun H=>HWeak (localMixed_weak_of_strong (hp.le.trans hpq) hq H),HStrong⟩,⟨HWeak,?_⟩⟩
  exact fun h=>localMixed_weak_of_strong (hp.le.trans hpq) hq (HStrong h)

theorem actualMain_all_strict {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    {p q:ℝ≥0∞}(hp:1≤p)(hpq:p≤q)(hs:actualMixedCriticalOrder α p q<s):
    mainPaperStrongBound α s γ κ τ p q univ:=by
  by_cases h:p=1∨q=⊤
  · exact (actual_main_singular_strict hα hα1 hp hpq h hs).1
  have hp':1<p:=lt_of_le_of_ne hp (Ne.symm (fun H=>h (Or.inl H)))
  obtain ⟨a,b,ha,hab,rfl,rfl⟩:=actualMain_real_exponents hp' hpq (fun H=>h (Or.inr H))
  exact actualMain_finite_strict hα hα1 hLarge hZero ha hab hs

theorem actualMain_cubic_critical_log_failure {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:γ≤0)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ¬actualMixedWeakBound α (actualMixedCriticalOrder α 3 3) γ 0 0 3 3 U:=by
  intro H
  have H':actualMixedWeakBound α (actualMixedCriticalOrder α 3 3) 0 0 0 3 3 U:=
    actualCriticalLog_weak_mono (by norm_num) hγ H
  have he:actualMixedCriticalOrder α 3 3=α/6:=by
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,actualMain_diagonal_large_order hα (by norm_num)]
    ring
  rw [he] at H'
  exact actualMixed_local_cubic_weak_failure hα hα1 le_rfl (by norm_num: (2:ℝ≥0∞)≤3) hU hne H'

end
end R532
