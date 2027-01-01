module

public import Gap.Moving.ObstacleComparison

open MeasureTheory Filter Set
open scoped ContDiff Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving

/-- The smooth telescoping partition for localized sources on adjacent
dyadic bands of the moving logarithmic level. -/
def movingDualBandBump (j : ℤ) (r : ℝ) : ℝ :=
  Real.smoothTransition (r-(j:ℝ)+1)-Real.smoothTransition (r-(j:ℝ))

theorem movingDualBandBump_smooth (j : ℤ) : ContDiff ℝ ∞ (movingDualBandBump j) := by
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem movingDualBandBump_bounds (j : ℤ) (r : ℝ) : movingDualBandBump j r ∈ Icc 0 1 := by
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)),
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩

theorem movingDualBandBump_zero {j : ℤ} {r : ℝ} (h : r ∉ Ioo ((j:ℝ)-1) ((j:ℝ)+1)) :
    movingDualBandBump j r = 0 := by
  unfold movingDualBandBump
  by_cases hL : r ≤ (j:ℝ)-1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hL]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [hL]),sub_self]
  · have hR : (j:ℝ)+1 ≤ r := le_of_not_gt fun hR ↦ h ⟨lt_of_not_ge hL,hR⟩
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hR]),
      Real.smoothTransition.one_of_one_le (by linarith only [hR]),sub_self]

/-- The derivative bound of the smooth partition is the same for every
integer band index. -/
theorem movingDualBandBump_uniform_derivative :
    ∃ D ≥ 0, ∀ j : ℤ, ∀ r, |deriv (movingDualBandBump j) r| ≤ D := by
  obtain ⟨D,hD⟩ := smoothTransition_lipschitz
  refine ⟨(D:ℝ)+(D:ℝ),by positivity,?_⟩
  intro j r
  have hL₁ : HasDerivAt (fun x : ℝ ↦ x-(j:ℝ)+1) 1 r :=
    ((hasDerivAt_id r).sub_const _).add_const _
  have hL₂ : HasDerivAt (fun x : ℝ ↦ x-(j:ℝ)) 1 r :=
    (hasDerivAt_id r).sub_const _
  have hC : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hSmooth : Differentiable ℝ Real.smoothTransition := hC.differentiable one_ne_zero
  have h₁ := ((hSmooth (r-(j:ℝ)+1)).hasDerivAt.comp r hL₁)
  have h₂ := ((hSmooth (r-(j:ℝ))).hasDerivAt.comp r hL₂)
  have he : deriv (movingDualBandBump j) r =
      deriv Real.smoothTransition (r-(j:ℝ)+1)-deriv Real.smoothTransition (r-(j:ℝ)) := by
    change deriv ((Real.smoothTransition ∘ fun x : ℝ ↦ x-(j:ℝ)+1) -
      (Real.smoothTransition ∘ fun x : ℝ ↦ x-(j:ℝ))) r = _
    simpa only [one_mul,mul_one] using (h₁.sub h₂).deriv
  rw [he]
  have hTri : |deriv Real.smoothTransition (r-(j:ℝ)+1)-deriv Real.smoothTransition (r-(j:ℝ))| ≤
      |deriv Real.smoothTransition (r-(j:ℝ)+1)|+|deriv Real.smoothTransition (r-(j:ℝ))| := by
    simpa using abs_sub_le (deriv Real.smoothTransition (r-(j:ℝ)+1)) 0 (deriv Real.smoothTransition (r-(j:ℝ)))
  exact hTri.trans (add_le_add
    (Real.norm_eq_abs _ ▸ norm_deriv_le_of_lipschitz (x₀ := r-(j:ℝ)+1) hD)
    (Real.norm_eq_abs _ ▸ norm_deriv_le_of_lipschitz (x₀ := r-(j:ℝ)) hD))

theorem movingDualBandBump_finite_sum (k : ℤ) (N : ℕ) (r : ℝ) :
    (∑ j ∈ Finset.range N,movingDualBandBump (k+j) r) =
      Real.smoothTransition (r-(k:ℝ)+1)-Real.smoothTransition (r-(k:ℝ)-(N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      unfold movingDualBandBump
      rw [Int.cast_add,Int.cast_natCast,Nat.cast_succ]
      have h₁ : r-((k:ℝ)+(N:ℝ))+1 = r-(k:ℝ)-(N:ℝ)+1 := by ring
      have h₂ : r-((k:ℝ)+(N:ℝ)) = r-(k:ℝ)-((N:ℝ)+1)+1 := by ring
      rw [h₁,h₂]
      ring

/-- Every finite logarithmic range has an exact finite decomposition into
the physical band bumps, with endpoint indices far enough to cover it. -/
theorem movingDualBandBump_partition {k : ℤ} {N : ℕ} {r : ℝ}
    (h₁ : (k:ℝ) ≤ r) (h₂ : r ≤ (k:ℝ)+(N:ℝ)-1) :
    (∑ j ∈ Finset.range N,movingDualBandBump (k+j) r) = 1 := by
  rw [movingDualBandBump_finite_sum,
    Real.smoothTransition.one_of_one_le (by linarith only [h₁]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [h₂]),sub_zero]

end YauGap.Geometry
