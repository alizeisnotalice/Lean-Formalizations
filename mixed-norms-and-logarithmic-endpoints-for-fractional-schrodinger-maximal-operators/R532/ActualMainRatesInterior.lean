module
public import R532.ActualMainSingularClassify
public import R532.ShortInteriorMainRegion
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_interior_physical_maximal_eq (α s γ:ℝ)(g:GlideSchwartz):
    shortInteriorPhysicalMaximal α s γ g=actualEndpointMaximal α s γ 0 0 g:=rfl

theorem actualMain_rates_interior_of_diagonal_zero {α p q s γ:ℝ}
    (hα:0<α)(hα1:α<1)(hp:1<p)(hpq:p≤q)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    (hRange:actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)<s ∨
      s=actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)∧(p,q)≠(3,3)∧0≤γ):
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)≤ shortInteriorPositiveOperatorNorm α s γ p q T ∧
      shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T ∧
      shortInteriorOperatorNorm α s γ p q T≤ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T):=by
  apply shortInterior_rates_from_main hα hα1.le hp hpq hRange
  intro r g h
  have hp1:1≤ENNReal.ofReal p:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp.le
  have H:mainPaperStrongBound α r g 0 0 (ENNReal.ofReal p) (ENNReal.ofReal q) univ:=by
    rcases h with hs|⟨rfl,hNon,hγ⟩
    · exact actualMain_finite_strict hα hα1 hLarge hZero hp hpq hs
    · have h':¬(p=3∧q=3):=fun hh=>hNon (Prod.ext hh.1 hh.2)
      exact actualCriticalLog_strong_transfer hp1 hγ
        (actualMain_paper_of_movingStrong (actualMain_finite_critical_of_diagonal_zero hα hα1 hLarge hZero hp hpq h'))
  unfold mainPaperStrongBound at H
  simpa only [actualMain_interior_physical_maximal_eq,Measure.restrict_univ] using H

end
end R532
