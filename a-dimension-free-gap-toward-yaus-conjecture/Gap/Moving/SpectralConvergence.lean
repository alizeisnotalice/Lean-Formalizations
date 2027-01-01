module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public noncomputable section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace YauGap.Moving

/-- Dominated convergence of actual coordinates gives strong Hilbert convergence. -/
theorem tendsto_of_dominated_hilbert_coordinates {β ι G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (b : HilbertBasis ι ℝ G) (F : Filter β) (u : β → G) (v d : G) (C : ℝ)
    (hcoord : ∀ i, Tendsto (fun k => b.repr (u k) i) F (𝓝 (b.repr v i)))
    (hbound : ∀ᶠ k in F, ∀ i, |b.repr (u k - v) i| ≤ C * |b.repr d i|) :
    Tendsto u F (𝓝 v) := by
  let D := fun k i => (b.repr (u k - v) i)^2
  have hD k : (∑' i, D k i) = ‖u k - v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [Real.inner_apply]
    exact pow_two _
  have hsum : Summable (fun i => C^2 * |b.repr d i|^2) := by
    have hs := (lp.hasSum_inner (𝕜 := ℝ) (b.repr d) (b.repr d)).summable.mul_left (C^2)
    simp only [sq_abs]
    simpa only [Real.inner_apply, pow_two] using hs
  have hlim (i : ι) : Tendsto (fun k => D k i) F (𝓝 0) := by
    have hs := ((hcoord i).sub
      (tendsto_const_nhds (x := b.repr v i))).pow 2
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), D, map_sub, FunLike.coe_sub,
      Pi.sub_apply] using hs
  have hdom : ∀ᶠ k in F, ∀ i, ‖D k i‖ ≤ C^2 * |b.repr d i|^2 := by
    filter_upwards [hbound] with k hk i
    change ‖(b.repr (u k-v) i)^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs (b.repr (u k-v) i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk i) _
  have ht := tendsto_tsum_of_dominated_convergence hsum hlim hdom
  rw [tsum_zero] at ht
  simp only [hD] at ht
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using hs

end YauGap.Moving
