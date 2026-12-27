module

public import Caloric.ActualAnalyticBourgainGap
public import Caloric.ActualHarmonicComponent
public import Caloric.ActualHarmonicProbability

@[expose] public section


/-! Combined strict caloric comparison, retaining precisely the
remaining original bounded connected planar harmonic upper-dimensional
carrier assertion as an explicit hypothesis. No full Jones--Wolff
claim or analytic harmonic-Perron identification is hidden here. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual

theorem bgAnalytic_gap_comparison_two_of_JW_connected
    (hJW:JonesWolffConnectedBoundedBrownian):
    bgAnalyticBourgainGap 2<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 2∧harmonicGap 2=1:=by
  have hh:=harmonicGap_two_of_JW_connected hJW
  refine ⟨bgAnalyticBourgainGap_strict 2 (by norm_num),?_,hh⟩
  rw [hh]
  norm_num

theorem bgAnalytic_gap_pair_of_JW_connected
    (hJW:JonesWolffConnectedBoundedBrownian):
    (bgAnalyticBourgainGap 1<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 1∧harmonicGap 1=1)∧
    (bgAnalyticBourgainGap 2<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 2∧harmonicGap 2=1):=
  ⟨bgAnalytic_gap_comparison_one,bgAnalytic_gap_comparison_two_of_JW_connected hJW⟩

-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms bgAnalytic_gap_comparison_two_of_JW_connected
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms bgAnalytic_gap_pair_of_JW_connected
end Caloric.Actual
