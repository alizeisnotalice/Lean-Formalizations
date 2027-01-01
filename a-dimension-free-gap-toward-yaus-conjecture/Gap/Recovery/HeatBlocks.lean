module

public import Gap.Recovery.HeatLaplace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory BoundedContinuousFunction

def evalBoundedContinuous {M : Type*} [TopologicalSpace M] (x : M) : (M →ᵇ ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun f => f x
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : (M →ᵇ ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
    (fun f => by simpa using f.norm_coe_le_norm x)

@[simp]
theorem evalBoundedContinuous_apply {M : Type*} [TopologicalSpace M] (x : M) (f : M →ᵇ ℝ) :
    evalBoundedContinuous x f = f x := rfl

/-- The heat primitive of a positive bounded continuous field, with the
whole time integration taking place in the supremum-norm space. -/
def heatPrimitive {M : Type*} [TopologicalSpace M]
    (P : ℝ → (M →ᵇ ℝ) →L[ℝ] (M →ᵇ ℝ)) (l : ℝ) (f : M →ᵇ ℝ) : M →ᵇ ℝ :=
  ∫ r in 0..l, P r f

/-- Markov composition gives the uniform upper bound on every block from
the first heat primitive. No comparison of pointwise densities is used. -/
theorem heatBlock_bound_of_primitive {M : Type*} [TopologicalSpace M]
    (P : ℝ → (M →ᵇ ℝ) →L[ℝ] (M →ᵇ ℝ)) (l B : ℝ) (hl : 0 < l)
    (f : M →ᵇ ℝ) (hInt : IntervalIntegrable (fun r => P r f) volume 0 l)
    (hComposition : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P (u + v) f = P v (P u f))
    (hMonotone : ∀ r ≥ 0, ∀ g h : M →ᵇ ℝ, (∀ x, g x ≤ h x) → ∀ x, P r g x ≤ P r h x)
    (hConst : ∀ r ≥ 0, P r (const M B) = const M B)
    (hFirst : ∀ x, heatPrimitive P l f x ≤ B)
    (k : ℕ) (x : M) :
    (∫ r in heatBlock l k, P r f x) ≤ B := by
  let d : ℝ := (k : ℝ) * l
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg k) hl.le
  have hShift : heatBlock l k = Set.Ioc (0 + d) (l + d) := by
    unfold heatBlock d
    congr 1 <;> ring
  rw [hShift, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_comp_add_right]
  have hCompEq :
      ∫ r in 0..l, P (r + d) f x = ∫ r in 0..l, P d (P r f) x := by
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [Set.uIcc_of_le hl.le] at hr
    exact congrArg (fun g : M →ᵇ ℝ => g x) (hComposition r d hr.1 hd)
  rw [hCompEq]
  have hEvalInt :
      (∫ r in 0..l, P d (P r f) x) = P d (heatPrimitive P l f) x := by
    rw [heatPrimitive, intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le]
    exact ((evalBoundedContinuous x).comp (P d)).integral_comp_comm hInt.1
  rw [hEvalInt]
  have h := hMonotone d hd (heatPrimitive P l f) (const M B) hFirst x
  simpa [hConst d hd] using h

/-- The semigroup step in the proof of M.37 from the actual finite-time
heat primitive to the Laplace resolvent potential. -/
theorem heatLaplace_bound_of_primitive {M : Type*} [TopologicalSpace M]
    (P : ℝ → (M →ᵇ ℝ) →L[ℝ] (M →ᵇ ℝ)) (l B : ℝ) (hl : 0 < l)
    (f : M →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hInt : Continuous (fun r => P r f))
    (hDamped : IntegrableOn (fun r => Real.exp (-r / l) • P r f) (Set.Ioi 0))
    (hComposition : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P (u + v) f = P v (P u f))
    (hMonotone : ∀ r ≥ 0, ∀ g h : M →ᵇ ℝ, (∀ x, g x ≤ h x) → ∀ x, P r g x ≤ P r h x)
    (hConst : ∀ r ≥ 0, P r (const M B) = const M B)
    (hFirst : ∀ x, heatPrimitive P l f x ≤ B) (x : M) :
    0 ≤ (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r / l) * P r f x) ∧
      (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r / l) * P r f x) ≤ B / (1 - Real.exp (-1)) := by
  have hPos (r : ℝ) (hr : 0 < r) : 0 ≤ P r f x := by
    simpa using hMonotone r hr.le 0 f (by simpa using hf) x
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi
      (fun r hr => mul_nonneg (Real.exp_nonneg _) (hPos r hr))
  apply heatLaplace_le_of_blocks l B hl _ hPos
  · intro k
    exact (((evalBoundedContinuous x).continuous.comp hInt).intervalIntegrable
      ((k : ℝ) * l) (((k : ℝ) + 1) * l)).1
  · exact (evalBoundedContinuous x).integrable_comp hDamped
  · intro k
    exact heatBlock_bound_of_primitive P l B hl f (hInt.intervalIntegrable _ _)
      hComposition hMonotone hConst hFirst k x

end YauGap.Recovery
