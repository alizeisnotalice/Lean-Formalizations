module
public import R564R566.PolynomialLabel
public import R564R566.CircleHexagon
public import R564R566.BoxCorollary
public import R564R566.FiniteRecGeneral
public import R564R566.ConditionLp
public import R564R566.MixedRadixLiteral
public import R564R566.RecurrenceSeparation
public import R564R566.ExtractionLemma
public import R564R566.ParameterTheorem10
public import R564R566.ConvergenceSeparation
@[expose] public section
noncomputable section
open scoped BigOperators
namespace PTZ.R564R566

theorem lemma_direction {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (x : Fin (2*p-2) → ℤ) (t : ℤ) :
    (∀ i : Fin (2*p-2), let s := t • axis i;
       labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = 0) ∧
    (let s := t • diagonal (2*p-2);
      labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = (t : ZMod p)) ∧
    (∀ (s y : Fin (2*p-2) → ℤ), (∃ i, s = t • axis i) ∨ s = t • diagonal (2*p-2) →
      circularA p (x+s) y - circularA p x y + circularB p x (y+s) - circularB p x y =
        ZMod.toAddCircle (labelQ p s)) := by
  exact complete_direction hp x t

open Set MeasureTheory
open scoped Pointwise ENNReal

theorem proposition_area :
    (∀ U V W : Set UnitAddCircle, MeasurableSet U → MeasurableSet V → MeasurableSet W →
      (∃ ξ : UnitAddCircle,ξ∉U+V-W) → unitCircleTripleIntegral U V W ≤ 1/12) ∧
    (∃ ξ : UnitAddCircle,ξ∉centeredArc (1/6)+centeredArc (1/6)-centeredArc (1/6)) ∧
    unitCircleTripleIntegral (centeredArc (1/6)) (centeredArc (1/6)) (centeredArc (1/6))=1/12 := by
  exact complete_area

theorem corollary_boxes (B : ParameterBoxes)
    (hSum : ∀ u v : ℝ, 0 < u → u < v → v < 1 → Summable (boxBudget B u v)) :
    Absorbs (boxRho B) (boxGamma B) (boxTerminals B) := by
  exact corollary_boxes_actual B hSum

end PTZ.R564R566
