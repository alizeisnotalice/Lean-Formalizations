module

public import Gap.Recovery.FiniteIncrementProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory
open scoped ENNReal

variable {G X : Type*} [MeasurableSpace G]

/-- Number of equal steps at a given dyadic refinement depth. -/
def dyadicStepCount : ℕ → ℕ
  | 0 => 1
  | m+1 => dyadicStepCount m + dyadicStepCount m

/-- Duration of the equal increments in the actual dyadic rotation law. -/
def dyadicStepSize : ℕ → ℝ → ℝ
  | 0,t => t
  | m+1,t => dyadicStepSize m (t/2)

theorem dyadicStepCount_pos (m : ℕ) : 0 < dyadicStepCount m := by
  induction m with
  | zero => decide
  | succ m ih => exact add_pos ih ih

theorem dyadicStepSize_pos (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < dyadicStepSize m t := by
  induction m generalizing t with
  | zero => exact ht
  | succ m ih => exact ih (half_pos ht)

theorem dyadicStepCount_mul_size (m : ℕ) (t : ℝ) :
    (dyadicStepCount m : ℝ) * dyadicStepSize m t = t := by
  induction m generalizing t with
  | zero => simp [dyadicStepCount, dyadicStepSize]
  | succ m ih =>
    change ((dyadicStepCount m+dyadicStepCount m : ℕ) : ℝ) * dyadicStepSize m (t/2) = _
    push_cast
    rw [add_mul, ih]
    ring

/-- Rebracket the consecutive dyadic rotations as a flat list. -/
def dyadicFlatten : (m : ℕ) → DyadicRotationSegment G m → FiniteIncrements G (dyadicStepCount m)
  | 0,g => (g,PUnit.unit)
  | m+1,p => finiteIncrementsAppend (dyadicStepCount m) (dyadicStepCount m)
      (dyadicFlatten m p.1,dyadicFlatten m p.2)

theorem dyadicFlatten_measurable : ∀ m, Measurable (dyadicFlatten (G := G) m) := by
  intro m
  induction m with
  | zero => exact measurable_id.prodMk measurable_const
  | succ m ih =>
    exact (finiteIncrementsAppend_measurable _ _).comp
      ((ih.comp measurable_fst).prodMk (ih.comp measurable_snd))

def dyadicEqualLaw (μ : Measure G) : (m : ℕ) → Measure (DyadicRotationSegment G m)
  | 0 => μ
  | m+1 => (dyadicEqualLaw μ m).prod (dyadicEqualLaw μ m)

instance dyadicEqualLaw_probability (μ : Measure G) [IsProbabilityMeasure μ] :
    ∀ m, IsProbabilityMeasure (dyadicEqualLaw μ m)
  | 0 => inferInstanceAs (IsProbabilityMeasure μ)
  | m+1 => by
    let _ := dyadicEqualLaw_probability μ m
    change IsProbabilityMeasure ((dyadicEqualLaw μ m).prod (dyadicEqualLaw μ m))
    infer_instance

theorem dyadicRotationLaw_eq_equalLaw (law : ℝ → Measure G) :
    ∀ m t, dyadicRotationLaw law m t = dyadicEqualLaw (law (dyadicStepSize m t)) m := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    change (dyadicRotationLaw law m (t/2)).prod (dyadicRotationLaw law m (t/2)) =
      (dyadicEqualLaw (law (dyadicStepSize m (t/2))) m).prod
        (dyadicEqualLaw (law (dyadicStepSize m (t/2))) m)
    rw [ih]

theorem dyadicFlatten_measurePreserving (μ : Measure G) [IsProbabilityMeasure μ] :
    ∀ m, MeasurePreserving (dyadicFlatten (G := G) m) (dyadicEqualLaw μ m)
      (finiteIncrementLaw μ (dyadicStepCount m)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨dyadicFlatten_measurable 0, ?_⟩
    change μ.map (fun g => (g, PUnit.unit)) = μ.prod (Measure.dirac PUnit.unit)
    exact (Measure.prod_dirac (μ := μ) PUnit.unit).symm
  | succ m ih =>
    exact (finiteIncrementsAppend_measurePreserving μ _ _).comp (ih.prod ih)

section Checkpoints

variable [Monoid G]

omit [MeasurableSpace G] in
theorem dyadicFlatten_end (T : G → X → X)
    (hT : ∀ g h x, T (g*h) x = T h (T g x)) :
    ∀ m (p : DyadicRotationSegment G m) (x : X),
      finiteIncrementsEnd T (dyadicStepCount m) (dyadicFlatten m p) x =
        T (dyadicRotationEndpoint m p) x := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro p x
    change finiteIncrementsEnd T _ (finiteIncrementsAppend _ _ (dyadicFlatten m p.1,dyadicFlatten m p.2)) x =
      T (dyadicRotationEndpoint m p.1 * dyadicRotationEndpoint m p.2) x
    rw [finiteIncrementsEnd_append,ih,ih,hT]

end Checkpoints

end YauGap.Recovery
