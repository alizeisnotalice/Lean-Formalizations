module

public import Gap.Recovery.DyadicOccupation
public import Gap.Recovery.ActualFiniteOccupation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory
open scoped ENNReal

variable {G X Y : Type*}

theorem finiteOccupation_factor (T : G → X → X) (F : X → ℝ≥0∞) (δ C : ℝ≥0∞) :
    ∀ m p x, finiteOccupation T (fun y => C*F y) δ m p x = C*finiteOccupation T F δ m p x := by
  intro m
  induction m with
  | zero => intros; simp [finiteOccupation]
  | succ m ih =>
    intro p x
    change δ*(C*F x) + finiteOccupation T (fun y => C*F y) δ m p.2 (T p.1 x) =
      C*(δ*F x + finiteOccupation T F δ m p.2 (T p.1 x))
    rw [ih,mul_add]
    ac_rfl

theorem finiteOccupation_pullback (T : G → X → X) (S : G → Y → Y)
    (F : Y → ℝ≥0∞) (δ : ℝ≥0∞) (u : X → Y) (hu : ∀ g x, u (T g x) = S g (u x)) :
    ∀ m p x, finiteOccupation T (F ∘ u) δ m p x = finiteOccupation S F δ m p (u x) := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro p x
    change δ*F (u x) + finiteOccupation T (F ∘ u) δ m p.2 (T p.1 x) =
      δ*F (u x) + finiteOccupation S F δ m p.2 (S p.1 (u x))
    rw [ih,hu]

variable [Monoid G]

theorem dyadicFlatten_occupation_mono (F H : G → ℝ≥0∞) (δ : ℝ≥0∞) :
    ∀ m (p : DyadicRotationSegment G m) q,
      (∀ g ∈ dyadicRotationCheckpoints m p, F (q*g) ≤ H (q*g)) →
      finiteOccupation (fun g q => q*g) F δ (dyadicStepCount m) (dyadicFlatten m p) q ≤
        finiteOccupation (fun g q => q*g) H δ (dyadicStepCount m) (dyadicFlatten m p) q := by
  intro m
  induction m with
  | zero =>
    intro p q h
    have hq := h 1 (by simp [dyadicRotationCheckpoints])
    simp only [mul_one] at hq
    simp only [dyadicStepCount,dyadicFlatten,finiteOccupation,add_zero]
    exact mul_le_mul_right hq _
  | succ m ih =>
    intro p q h
    let a := dyadicStepCount m
    let P := dyadicFlatten m p.1
    let Q := dyadicFlatten m p.2
    let T := fun g (q : G) => q*g
    change finiteOccupation T F δ (a+a) (finiteIncrementsAppend a a (P,Q)) q ≤
      finiteOccupation T H δ (a+a) (finiteIncrementsAppend a a (P,Q)) q
    rw [finiteOccupation_append,finiteOccupation_append,dyadicFlatten_end T
      (fun g h r => (mul_assoc r g h).symm)]
    apply add_le_add
    · apply ih p.1 q
      intro g hg
      exact h g (List.mem_append_left _ hg)
    · apply ih p.2 _
      intro g hg
      rw [show T (dyadicRotationEndpoint m p.1) q * g =
        q*(dyadicRotationEndpoint m p.1*g) from mul_assoc _ _ _]
      exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩))

end YauGap.Recovery
