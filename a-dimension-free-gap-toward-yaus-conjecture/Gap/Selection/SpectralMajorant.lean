module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace YauGap.Selection

variable {ι : Type*} [Fintype ι]

/-- A power of the normalized spectral band, evaluated at a point. -/
noncomputable def powerCoefficient (r z : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i, (r i)^m * z i

/-- The closed finite expression for the polarized power majorant. -/
noncomputable def geometricBandForm (r z w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (1-r i*r j)⁻¹ * (z i*w j)

/-- The normalized power-majorant series is a finite geometric quadratic
form, so it can be differentiated by differentiating the eigenfunctions. -/
theorem hasSum_geometricBandForm (r z w : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    HasSum (fun m => powerCoefficient r z m * powerCoefficient r w m)
      (geometricBandForm r z w) := by
  classical
  have hSeries (i j : ι) : HasSum (fun m => (r i*r j)^m * (z i*w j))
      ((1-r i*r j)⁻¹ * (z i*w j)) := by
    have h₀ := mul_nonneg (hr₀ i) (hr₀ j)
    have h₁ : r i*r j < 1 :=
      (mul_le_of_le_one_right (hr₀ i) (hr₁ j).le).trans_lt (hr₁ i)
    exact (hasSum_geometric_of_lt_one h₀ h₁).mul_right _
  have hSum : HasSum (fun m => ∑ i, ∑ j, (r i*r j)^m * (z i*w j))
      (geometricBandForm r z w) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hSeries i j))
  convert hSum using 1
  funext m
  unfold powerCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

theorem geometricBandForm_nonneg (r z : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    0 ≤ geometricBandForm r z z := by
  rw [← (hasSum_geometricBandForm r z z hr₀ hr₁).tsum_eq]
  exact tsum_nonneg (fun _ => mul_self_nonneg _)

/-- Shifting one normalized power gives the tail of the same nonnegative
series. The zeroth power is exactly the original low-band function. -/
theorem geometricBandForm_shift (r z : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    geometricBandForm r z z =
      (∑ i, z i)^2 + geometricBandForm r (fun i => r i*z i) (fun i => r i*z i) := by
  have h := hasSum_geometricBandForm r z z hr₀ hr₁
  have hShift := hasSum_geometricBandForm r (fun i => r i*z i) (fun i => r i*z i) hr₀ hr₁
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, ← hShift.tsum_eq]
  have hAtZero : powerCoefficient r z 0 = ∑ i, z i := by simp [powerCoefficient]
  have hAtSucc (m : ℕ) : powerCoefficient r z (m+1) =
      powerCoefficient r (fun i => r i*z i) m := by
    unfold powerCoefficient
    simp only [pow_succ, mul_assoc]
  simp only [hAtZero, hAtSucc, pow_two]

/-- Pointwise majorization of the square of the low-band function. -/
theorem sq_le_geometricBandForm (r z : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    (∑ i, z i)^2 ≤ geometricBandForm r z z := by
  rw [geometricBandForm_shift r z hr₀ hr₁]
  exact le_add_of_nonneg_right (geometricBandForm_nonneg r _ hr₀ hr₁)

private theorem geom_cross_twice_le_sq_sum (r z w : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    2*geometricBandForm r z w ≤ geometricBandForm r z z + geometricBandForm r w w := by
  let zₘ := powerCoefficient r z
  let wₘ := powerCoefficient r w
  have hCross := (hasSum_geometricBandForm r z w hr₀ hr₁).mul_left (2 : ℝ)
  have hSq := (hasSum_geometricBandForm r z z hr₀ hr₁).add (hasSum_geometricBandForm r w w hr₀ hr₁)
  rw [← hCross.tsum_eq, ← hSq.tsum_eq]
  apply hCross.summable.tsum_le_tsum _ hSq.summable
  intro m
  change 2*(zₘ m*wₘ m) ≤ zₘ m*zₘ m+wₘ m*wₘ m
  nlinarith only [sq_nonneg (zₘ m-wₘ m)]

/-- The cross term with one generator factor is absorbed by the same
majorant. This is the positive spectral form of the estimate `L w ≤ 2a w`. -/
theorem geometricBandForm_shift_cross_le (r z : ι → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    geometricBandForm r z (fun i => r i*z i) ≤ geometricBandForm r z z := by
  have hShift := geometricBandForm_shift r z hr₀ hr₁
  have hCross := geom_cross_twice_le_sq_sum r z (fun i => r i*z i) hr₀ hr₁
  linarith only [hShift, hCross, sq_nonneg (∑ i, z i)]

/-- The same geometric kernel is positive on vectors in any nonnegative
bilinear form. This controls the gradient-square terms of the physical
spectral majorant after applying the Leibniz rule. -/
theorem geometric_band_bilinear_nonneg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x, 0 ≤ B x x) (hSym : ∀ x y, B x y = B y x)
    (r : ι → ℝ) (z : ι → V) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) :
    0 ≤ ∑ i, ∑ j, (1-r i*r j)⁻¹ * B (z i) (z j) := by
  classical
  let mode (m : ℕ) := ∑ i, (r i)^m • z i
  have hTerm (i j : ι) : HasSum (fun m => (r i*r j)^m * B (z i) (z j))
      ((1-r i*r j)⁻¹ * B (z i) (z j)) :=
    (hasSum_geometric_of_lt_one (mul_nonneg (hr₀ i) (hr₀ j))
      ((mul_le_of_le_one_right (hr₀ i) (hr₁ j).le).trans_lt (hr₁ i))).mul_right _
  have hSum := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => hTerm i j))
  have hExpand (m : ℕ) : B (mode m) (mode m) = ∑ i, ∑ j, (r i*r j)^m * B (z i) (z j) := by
    simp only [mode, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, hSym (z j) (z i)]
    ring
  have h : HasSum (fun m => B (mode m) (mode m)) (∑ i, ∑ j, (1-r i*r j)⁻¹ * B (z i) (z j)) := by
    simpa only [hExpand] using hSum
  rw [← h.tsum_eq]
  exact tsum_nonneg (fun m => hB (mode m))

end YauGap.Selection
