module
public import R532.ActualOSWAnnularPacking

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Full actual concentrated-annulus product mass upper bound
from reverse physical thinness and the original Frostman bound.
This is the literal key inequality underlying the second case
of OSW Lemma 2.8. It uses the entire actual Borel pair measure,
not an assumed bound on the number of tubes or a chosen fiber. -/
theorem oswAnnularGlobal_bound (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G H:Set (ℂ × ℂ)}(hG:G ⊆ oswBox ×ˢ oswBox)(hH:H ⊆ G)(hHm:MeasurableSet H)
    {K s t C:ℝ}(hK:0 ≤ K)(hC:0 ≤ C)
    (hThin:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (hFrost:∀y:ℂ,∀r>0,ν.real (ball y r) ≤ C*r^t)
    (n:ℕ){ξ m:ℝ}(hξ:0<ξ)(hξ1:ξ ≤ 1)(hm:0 ≤ m):
    m*(μ.prod ν).real (oswAnnularAt ν H n ξ m) ≤ 
      102*K*(8*(rwScale 2 n/ξ))^s*C*(2*ξ)^t:=by
  let E:=oswAnnularAt ν H n ξ m
  let B:ℝ:=102*K*(8*(rwScale 2 n/ξ))^s*C*(2*ξ)^t
  have hδ:0<rwScale 2 n:=rwScale_pos (show 0<(2:ℕ) by norm_num) n
  have hBm:0 ≤ B:=by dsimp[B];positivity
  have hEm:MeasurableSet E:=oswAnnularAt_measurable ν hHm n ξ m
  have hRow(y:ℂ):m*μ.real {x|(x,y)∈E} ≤ B:=by
    by_cases hy:y∈oswBox
    · have H:=oswAnnularRow_bound μ ν hG hH hK hThin n y hy hξ hξ1 hm
      exact H.trans (by
        have hP:0 ≤ 102*K*(8*(rwScale 2 n/ξ))^s:=by positivity
        have HH:=mul_le_mul_of_nonneg_left (hFrost y (2*ξ) (by positivity)) hP
        dsimp[B]
        nlinarith only [HH])
    · have he:{x|(x,y)∈E}=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hy (hG (hH (oswAnnularAt_subset ν H n ξ m hx))).2
      rw [he,measureReal_empty,mul_zero];exact hBm
  have hPoint(y:ℂ):ENNReal.ofReal m * μ ((fun x:ℂ=>(x,y)) ⁻¹' E) ≤ ENNReal.ofReal B:=by
    have H:=ENNReal.ofReal_le_ofReal (hRow y)
    rw [ENNReal.ofReal_mul hm,Measure.real,ENNReal.ofReal_toReal (measure_lt_top _ _).ne] at H
    exact H
  have hF:Measurable (fun y=>μ ((fun x:ℂ=>(x,y)) ⁻¹' E)):=
    measurable_measure_prodMk_right hEm
  have hInt:ENNReal.ofReal m*(μ.prod ν) E ≤ ENNReal.ofReal B:=by
    rw [Measure.prod_apply_symm hEm,←lintegral_const_mul _ hF]
    exact (lintegral_mono hPoint).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hInt
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm,ENNReal.toReal_ofReal hBm] at H
  exact H

end
end R532
