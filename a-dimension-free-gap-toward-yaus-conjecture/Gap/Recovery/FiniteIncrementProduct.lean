module

public import Gap.Recovery.FiniteOccupation
public import Gap.Recovery.DyadicRotation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory

variable {G X : Type*} [MeasurableSpace G]

/-- Concatenation just rebrackets the independent factors. -/
def finiteIncrementsAppend : (a b : ℕ) →
    FiniteIncrements G a × FiniteIncrements G b → FiniteIncrements G (b+a)
  | 0, _, p => p.2
  | a+1, b, p => (p.1.1, finiteIncrementsAppend a b (p.1.2,p.2))

theorem finiteIncrementsAppend_measurable :
    ∀ a b : ℕ, Measurable (finiteIncrementsAppend (G := G) a b) := by
  intro a
  induction a with
  | zero => exact fun b => measurable_snd
  | succ a ih =>
    intro b
    exact measurable_fst.fst.prodMk ((ih b).comp (measurable_fst.snd.prodMk measurable_snd))

theorem finiteIncrementsAppend_measurePreserving (μ : Measure G) [IsProbabilityMeasure μ] :
    ∀ a b, MeasurePreserving (finiteIncrementsAppend (G := G) a b)
      ((finiteIncrementLaw μ a).prod (finiteIncrementLaw μ b)) (finiteIncrementLaw μ (b+a)) := by
  intro a
  induction a with
  | zero =>
    intro b
    exact measurePreserving_snd
  | succ a ih =>
    intro b
    let A := finiteIncrementLaw μ a
    let B := finiteIncrementLaw μ b
    have h := (MeasurePreserving.id μ).prod (ih b)
    exact h.comp (measurePreserving_prodAssoc μ A B)

/-- Iterate the state update along the ordered list of increments. -/
def finiteIncrementsEnd (T : G → X → X) :
    (m : ℕ) → FiniteIncrements G m → X → X
  | 0, _, x => x
  | m+1, p, x => finiteIncrementsEnd T m p.2 (T p.1 x)

omit [MeasurableSpace G] in
theorem finiteIncrementsEnd_append (T : G → X → X) :
    ∀ a b (pa : FiniteIncrements G a) (pb : FiniteIncrements G b) (x : X),
      finiteIncrementsEnd T (b+a) (finiteIncrementsAppend a b (pa,pb)) x =
        finiteIncrementsEnd T b pb (finiteIncrementsEnd T a pa x) := by
  intro a
  induction a with
  | zero => intros; rfl
  | succ a ih =>
    intro b pa pb x
    exact ih b pa.2 pb (T pa.1 x)

open scoped ENNReal

omit [MeasurableSpace G] in
theorem finiteOccupation_append (T : G → X → X) (F : X → ℝ≥0∞) (δ : ℝ≥0∞) :
    ∀ a b (pa : FiniteIncrements G a) (pb : FiniteIncrements G b) (x : X),
      finiteOccupation T F δ (b+a) (finiteIncrementsAppend a b (pa,pb)) x =
        finiteOccupation T F δ a pa x + finiteOccupation T F δ b pb (finiteIncrementsEnd T a pa x) := by
  intro a
  induction a with
  | zero => intros; simp [finiteIncrementsAppend,finiteOccupation,finiteIncrementsEnd]
  | succ a ih =>
    intro b pa pb x
    change δ*F x + finiteOccupation T F δ (b+a) (finiteIncrementsAppend a b (pa.2,pb)) (T pa.1 x) =
      (δ*F x + finiteOccupation T F δ a pa.2 (T pa.1 x)) +
        finiteOccupation T F δ b pb (finiteIncrementsEnd T a pa.2 (T pa.1 x))
    rw [ih, add_assoc]

end YauGap.Recovery
