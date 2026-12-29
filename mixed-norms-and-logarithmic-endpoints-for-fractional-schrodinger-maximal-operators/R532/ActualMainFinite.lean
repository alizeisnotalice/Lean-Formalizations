module
public import R532.ActualMainFiniteGeometry
public import R532.ActualDiagonalCriticalSmall
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def ActualMainLargeDiagonal (α:ℝ):Prop:=∀p:ℝ,3<p →
  ActualMovingStrong α (α*(1/2-1/p)) p p

def ActualMainZeroRegion (α:ℝ):Prop:=∀p q:ℝ,1<p→p≤2→2*p≤q→
  ActualMovingStrong α (1/p-1/q) p q

theorem actualMain_moving_boundary {α:ℝ}(hα:0<α)(hα1:α<1)
    (hZero:ActualMainZeroRegion α):ActualMovingEndpointLaw α:=by
  intro p hp hp3
  refine ⟨diagonalCritical_strong_lt_three hα hα1 hp hp3,?_⟩
  by_cases h:p≤2
  · rw [actualMovingOrder_edge_small α (by linarith) h,actualMovingEdgeQ_eq_small h]
    have H:=hZero p (2*p) hp h le_rfl
    have he:1/p-1/(2*p)=1/(2*p):=by ring
    rw [he] at H
    exact H
  · have hp2:2<p:=lt_of_not_ge h
    rw [actualMovingOrder_edge_large α hp2.le,actualMovingEdgeQ_eq_large hp2.le]
    exact actualCrossing_full_strong hα hα1 hp2 hp3

/-- Exact original nonsingular finite endpoint classification, assembled
from the independently verified genuine geometric and Fourier branches.
Only the explicit external p>3 diagonal and zero-region law remain as
separate inputs pending their verified source adoption. -/
theorem actualMain_finite_critical_of_diagonal_zero {α:ℝ}(hα:0<α)(hα1:α<1)
    (hLarge:ActualMainLargeDiagonal α)(hZero:ActualMainZeroRegion α)
    {p q:ℝ}(hp:1<p)(hpq:p≤q)(hNon:¬(p=3∧q=3)):
    ActualMovingStrong α (actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)) p q:=by
  have hp0:0<p:=by linarith
  have hq0:0<q:=hp0.trans_le hpq
  by_cases hEq:p=q
  · subst q
    by_cases h:p<3
    · rw [actualMain_diagonal_small_order hα hp h]
      exact diagonalCritical_strong_lt_three hα hα1 hp h
    · have hp3:3<p:=by
        by_contra H;have hE:p=3:=le_antisymm (le_of_not_gt H) (le_of_not_gt h)
        exact hNon ⟨hE,hE⟩
      rw [actualMain_diagonal_large_order hα hp3.le]
      exact hLarge p hp3
  have hpq':p<q:=lt_of_le_of_ne hpq hEq
  by_cases hp2:p≤2
  · by_cases hq:2*p≤q
    · rw [actualMain_zero_order hα hp0 hp2 hq]
      exact hZero p q hp hp2 hq
    · have hp3:p<3:=by linarith
      have h:ActualMovingInterior p q:=⟨hp,hp3,hpq',by rw [actualMovingEdgeQ_eq_small hp2];exact lt_of_not_ge hq⟩
      rw [actualMain_moving_order hα h]
      exact actualMoving_strong_of_boundary hα hα1 (actualMain_moving_boundary hα hα1 hZero) h
  · have hp2':2<p:=lt_of_not_ge hp2
    by_cases hp3:p<3
    · rcases lt_trichotomy q (2*p/(p-1)) with hq|hq|hq
      · have h:ActualMovingInterior p q:=⟨hp,hp3,hpq',by rw [actualMovingEdgeQ_eq_large hp2'.le];exact hq⟩
        rw [actualMain_moving_order hα h]
        exact actualMoving_strong_of_boundary hα hα1 (actualMain_moving_boundary hα hα1 hZero) h
      · subst q
        rw [actualMain_crossing_order hα hp2' hp3]
        exact actualCrossing_full_strong hα hα1 hp2' hp3
      · rw [actualMain_focusing_order hα hp2' hpq hq]
        exact actualFocusing_full_strong hα hα1 hp2' hpq' hq
    · have hp3':3≤p:=le_of_not_gt hp3
      have hQ:2*p/(p-1)<q:=((div_le_iff₀ (by linarith)).mpr (by nlinarith : 2*p≤p*(p-1))).trans_lt hpq'
      rw [actualMain_focusing_order hα hp2' hpq hQ]
      exact actualFocusing_full_strong hα hα1 hp2' hpq' hQ

end
end R532
