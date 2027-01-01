module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic

@[expose] public section

namespace YauGap

variable {ι : Type*} [Fintype ι]

/-- Curl of the two symmetric-tensor slots, in an orthonormal frame. -/
def columnCurl (dW : ι → ι → ι → ℝ) (i j k : ι) : ℝ := dW i j k - dW j i k

theorem columnCurl_energy (dW : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, columnCurl dW i j k ^ 2) / 2 =
      (∑ i, ∑ j, ∑ k, dW i j k ^ 2) - ∑ i, ∑ j, ∑ k, dW i j k * dW j i k := by
  have swapSq : (∑ i, ∑ j, ∑ k, dW j i k ^ 2) = ∑ i, ∑ j, ∑ k, dW i j k ^ 2 := by
    rw [Finset.sum_comm]
  have hrow (i j k) : columnCurl dW i j k ^ 2 =
      dW i j k ^ 2 + dW j i k ^ 2 - 2 * (dW i j k * dW j i k) := by
    unfold columnCurl
    ring
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, swapSq]
  ring

variable [DecidableEq ι]

/-- The constant-curvature commutator component on a covariant symmetric
two-tensor, with the slots contracted as in the curl and divergence identity. -/
noncomputable def sphereCurvatureCommutator (n : ℝ) (W : ι → ι → ℝ) (i j k : ι) : ℝ :=
  (W j k - (if i = j then W i k else 0) + (if i = k then W i j else 0) -
    (if j = k then W i i else 0)) / n

theorem curvatureCommutator_trace (n : ℝ) (W : ι → ι → ℝ)
    (hW : ∀ i j, W i j = W j i) (j k : ι) :
    (∑ i, sphereCurvatureCommutator n W i j k) =
      ((Fintype.card ι : ℝ) * W j k - if j = k then ∑ i, W i i else 0) / n := by
  simp only [sphereCurvatureCommutator, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hW k j]
  split <;> simp

theorem curvatureCommutator_pairing (n : ℝ) (W : ι → ι → ℝ)
    (hW : ∀ i j, W i j = W j i) :
    (∑ j, ∑ k, W j k * (∑ i, sphereCurvatureCommutator n W i j k)) =
      ((Fintype.card ι : ℝ) * (∑ j, ∑ k, (W j k)^2) - (∑ i, W i i)^2) / n := by
  simp only [curvatureCommutator_trace n W hW, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hh (j k) :
      W j k * ((Fintype.card ι : ℝ) * W j k - if j = k then ∑ i, W i i else 0) =
      (Fintype.card ι : ℝ) * W j k ^ 2 - if j = k then W j j * (∑ i, W i i) else 0 := by
    split
    · next he => subst k; ring
    · simp_all
      ring
  simp only [hh, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, pow_two]

end YauGap
