module

public import Gap.Angular.QuadraticSeminorm
public import Gap.Angular.ActualClippedEnergy
public import Gap.Selection.PhysicalDefectForm

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter InnerProductSpace Geometry Selection
open scoped ContDiff InnerProductSpace

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- A pointwise finite family of cotangent directions tested against any
positive-semidefinite stress. The estimate uses the squared coefficient
sum and carries no factor depending on the number of directions. -/
theorem quadratic_weighted_sum_square (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ x y, B x y = B y x) (hPos : ∀ x, 0 ≤ B x x)
    (I : Finset ι) (c : ι → ℝ) (v : ι → V) :
    B (∑ i ∈ I, c i • v i) (∑ i ∈ I, c i • v i) ≤
      (∑ i ∈ I, (c i)^2)*(∑ i ∈ I, B (v i) (v i)) := by
  let N := quadraticSeminorm B hSymm hPos
  have hN : N (∑ i ∈ I, c i • v i) ≤ ∑ i ∈ I, |c i| * Real.sqrt (B (v i) (v i)) := by
    calc
      _ ≤ ∑ i ∈ I, N (c i • v i) := by
        classical
        induction I using Finset.induction_on with
        | empty => simp
        | insert i J hi hJ =>
          rw [Finset.sum_insert hi,Finset.sum_insert hi]
          exact (map_add_le_add N _ _).trans (add_le_add le_rfl hJ)
      _ = _ := by simp only [map_smul_eq_mul,Real.norm_eq_abs]; rfl
  have hBound := Real.sum_mul_le_sqrt_mul_sqrt I (fun i => |c i|) (fun i => Real.sqrt (B (v i) (v i)))
  simp only [sq_abs,Real.sq_sqrt (hPos _)] at hBound
  have hNonneg : 0 ≤ N (∑ i ∈ I, c i • v i) := apply_nonneg _ _
  have hSq := pow_le_pow_left₀ hNonneg (hN.trans hBound) 2
  change (Real.sqrt (B _ _))^2 ≤ _ at hSq
  rw [Real.sq_sqrt (hPos _),mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (c i)),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hPos (v i))] at hSq
  exact hSq

/-- Pointwise Cauchy–Schwarz in the actual stress energy. -/
theorem stress_weighted_sum_square {n : ℕ} {x : Amb n} {A : End n}
    (hA : Admissible x A) (I : Finset ι) (c : ι → ℝ) (v : ι → Amb n) :
    ⟪A (∑ i ∈ I, c i • v i),∑ i ∈ I, c i • v i⟫_ℝ ≤
      (∑ i ∈ I, (c i)^2)*(∑ i ∈ I, ⟪A (v i),v i⟫_ℝ) := by
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (pullInner A (ContinuousLinearMap.id ℝ (Amb n))).toLinearMap
  have hB (u v : Amb n) : B u v = ⟪A u,v⟫_ℝ := rfl
  simpa only [hB] using quadratic_weighted_sum_square B
    (fun u v => by rw [hB,hB,hA.2.1 u v,real_inner_comm]) hA.2.2.1 I c v

/-- The analogous round volume term has the same cardinality-free bound. -/
theorem round_weighted_sum_square {n : ℕ} (I : Finset ι) (c : ι → ℝ) (v : ι → Amb n) :
    ‖∑ i ∈ I, c i • v i‖^2 ≤ (∑ i ∈ I, (c i)^2)*(∑ i ∈ I, ‖v i‖^2) := by
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (innerSL ℝ (E := Amb n)).toLinearMap
  have hB (u v : Amb n) : B u v = ⟪u,v⟫_ℝ := rfl
  simpa only [hB,real_inner_self_eq_norm_sq] using quadratic_weighted_sum_square B
    (fun u v => by simp only [hB,real_inner_comm u v])
    (fun u => by rw [hB]; exact real_inner_self_nonneg) I c v

end YauGap.Endpoint
