module
public import R532.ActualCFJLZClosedSquare
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwFiniteCountingMeasure (E:Finset (ℝ×ℝ)):Measure (ℝ×ℝ):=
  ∑ z∈E,Measure.dirac z

theorem wwFiniteCountingMeasure_apply (E:Finset (ℝ×ℝ))(A:Set (ℝ×ℝ)):
    wwFiniteCountingMeasure E A=((E.filter (fun z=>z∈A)).card:ℝ≥0∞):=by
  classical
  induction E using Finset.induction_on with
  | empty=>simp [wwFiniteCountingMeasure]
  | @insert z E hz ih=>
    unfold wwFiniteCountingMeasure at ih ⊢
    rw [Finset.sum_insert hz,Measure.add_apply,ih,Measure.dirac_apply]
    by_cases h:z∈A
    · rw [Finset.filter_insert,if_pos h,Finset.card_insert_of_notMem (fun hz'=>hz (Finset.mem_of_mem_filter z hz')),
        Nat.cast_add,Nat.cast_one,Set.indicator_of_mem h,Pi.one_apply,add_comm]
    · rw [Finset.filter_insert,if_neg h,Set.indicator_of_notMem h,zero_add]

/-- A true coarse-scale Katz–Tao refinement of an arbitrary finite
Katz–Tao set in the closed unit square, using the actual counting
measure and the physical rounding selection, with absolute new
counting constant. This is the dimensional range 0<d<2 used for the
Wang–Wu line parameters. -/
theorem ww_coarse_KatzTao {E:Finset (ℝ×ℝ)}(hBox:(↑E:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    {δ ρ C d:ℝ}(hδ:0<δ)(hδρ:δ≤ρ)(hρ:ρ≤1)(hC:0<C)(hd:0<d)(hd2:d<2)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 →
      ((E.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤C*(r/δ)^d):
    ∃T⊆E, (E.card:ℝ)≤90*C*(ρ/δ)^d*(T.card:ℝ)∧
      (∀z∈T,∀w∈T,z≠w→ρ^2≤(z.1-w.1)^2+(z.2-w.2)^2)∧
      ∀q:ℝ×ℝ,∀r:ℝ,ρ ≤ r → r ≤ 1 →
        ((T.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤35*(r/ρ)^d:=by
  let μ:=wwFiniteCountingMeasure E
  let P: Set (ℝ×ℝ):=↑E
  let D:=C/δ^d
  have hD:0<D:=by positivity
  have hFrost:∀q:ℝ×ℝ,∀r:ℝ,ρ ≤ r → r ≤ 1 → μ (cfjlzEuclideanBall q r)≤ENNReal.ofReal (D*r^d):=by
    intro q r hr hr1
    have hR:0<r:=hδ.trans_le (hδρ.trans hr)
    have hH:=hCount q r (hδρ.trans hr) hr1
    rw [Real.div_rpow hR.le hδ.le] at hH
    unfold μ
    rw [wwFiniteCountingMeasure_apply]
    have hEq:D*r^d=C*(r^d/δ^d):=by unfold D;ring
    rw [hEq]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hH
  obtain ⟨T,hT,hMass,hSep,hBall⟩:=cfjlzMeasure_closed_separated_points
    (μ:=μ) (P:=P) E.finite_toSet.measurableSet hBox (hδ.trans_le hδρ) hρ hD hd hd2 hFrost
  have hM:μ.real P=E.card:=by
    unfold μ P Measure.real
    rw [wwFiniteCountingMeasure_apply]
    simp
  rw [hM] at hMass
  have hEq:90*D*ρ^d=90*C*(ρ/δ)^d:=by unfold D;rw [Real.div_rpow (hδ.trans_le hδρ).le hδ.le];ring
  rw [hEq] at hMass
  refine ⟨T,hT,?_,hSep,hBall⟩
  have hPos:0<90*C*(ρ/δ)^d:=mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos (hδ.trans_le hδρ) hδ) d)
  exact (div_le_iff₀ hPos).mp hMass |>.trans_eq (mul_comm _ _)

end
end R532
