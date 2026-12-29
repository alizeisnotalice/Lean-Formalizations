module
public import R532.CFJLZ36.Proposition36
public import R532.ActualDiagonalCriticalEndpoint
@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology SchwartzMap
noncomputable section

theorem diagonalCritical_strong_small {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2):
    ∃C>0,∀g:SchwartzMap ℝ ℂ,eLpNorm (actualEndpointMaximal α (α/(2*p)) 0 0 0 g) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=
  R532.CFJLZ36.actual_CFJLZ_prop37_lt_two_of_weak2 hα hα1 hp hp2 (diagonalCritical_two_weak hα hα1)

theorem diagonalCritical_strong_lt_three {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp3:p<3):
    ∃C>0,∀g:SchwartzMap ℝ ℂ,eLpNorm (actualEndpointMaximal α (α/(2*p)) 0 0 0 g) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  by_cases h:p<2
  · exact diagonalCritical_strong_small hα hα1 hp h
  · exact diagonalCritical_strong hα hα1 (le_of_not_gt h) hp3
end
end R532
