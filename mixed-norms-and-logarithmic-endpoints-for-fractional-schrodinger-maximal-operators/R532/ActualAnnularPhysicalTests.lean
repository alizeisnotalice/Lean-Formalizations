module
public import R532.ActualAnnularLpCross

@[expose] public section
namespace R532
open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
noncomputable section

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

/-- Every actual measurable choice of sharp interval and bounded phase
on an output square is one of the real-Hilbert tests. -/
def localTestSet (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)(U:Set ℝ):
    Set (AnnularL2 (volume.restrict (Ioc a b))) :=
  {v|∃(lo hi:ℝ→ℝ)(h:ℝ→ℂ),Measurable lo ∧ Measurable hi ∧ Measurable h ∧
     (∀u,a≤lo u∧hi u≤b) ∧ (∀u,‖h u‖≤1) ∧
     ∃hp:MemLp (actualFiniteAdjoint (volume.restrict U) (P.intervalTest G χ lo hi) h) 2
       (volume.restrict (Ioc a b)),
       v=hp.toLp (actualFiniteAdjoint (volume.restrict U) (P.intervalTest G χ lo hi) h)}

end AnnularPhase
end
end R532
