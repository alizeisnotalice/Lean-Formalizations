module

public import Gap.Selection.PhysicalMajorant

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped BigOperators ContDiff InnerProductSpace

namespace YauGap.Selection

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private theorem stress_generator_finset_sum (A : Amb n → End n)
    (s : Finset ι) (f : ι → Amb n → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Lop A (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, Lop A (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact map_zero (smoothStressGenerator (A := A))
  | @insert i s hi ih =>
      have hsum : ContDiff ℝ ∞ (fun x => ∑ j ∈ s, f j x) :=
        ContDiff.sum (fun j _ => hf j)
      simp only [Finset.sum_insert hi]
      change Lop A (f i + (fun x => ∑ j ∈ s, f j x)) =
        Lop A (f i) + (fun x => ∑ j ∈ s, Lop A (f j) x)
      rw [stress_generator_add (hf i) hsum, ih]

private theorem geometricBandForm_symm (r z w : ι → ℝ) :
    geometricBandForm r z w = geometricBandForm r w z := by
  unfold geometricBandForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (r j) (r i), mul_comm (z j) (w i)]

def bandEigenResidual (A : Amb n → End n) (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (j : ι) (x : Amb n) :=
  Lop A (u j) x - (3/4)*r j*u j x

def bandGeneratorError (A : Amb n → End n) (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (x : Amb n) : ℝ :=
  ∑ i, ∑ j, (1-r i*r j)⁻¹ *
    (u i x * bandEigenResidual A r u j x + u j x * bandEigenResidual A r u i x)

theorem lowBandMajorant_generator_residual_le {A : Amb n → End n} (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (x : Amb n) (hA : Admissible x (A x)) :
    Lop A (lowBandMajorant r u) x ≤ (3/2)*lowBandMajorant r u x + bandGeneratorError A r u x := by
  classical
  let z (i : ι) := u i x
  let w (i : ι) := r i * z i
  let k (i j : ι) := (1-r i*r j)⁻¹
  let d (i : ι) := gradient (u i) x
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ := (innerSL ℝ).toLinearMap₁₂.comp (A x).toLinearMap
  have hB (v : Amb n) : 0 ≤ B v v := hA.2.2.1 v
  have hSym (v w : Amb n) : B v w = B w v :=
    (hA.2.1 v w).trans (real_inner_comm _ _)
  have hGrad : 0 ≤ ∑ i, ∑ j, k i j * B (d i) (d j) :=
    geometric_band_bilinear_nonneg B hB hSym r d hr₀ hr₁
  have hScale (i j : ι) : ContDiff ℝ ∞ (fun y => k i j*(u i y*u j y)) :=
    contDiff_const.mul ((hu i).mul (hu j))
  have hSum (i : ι) : ContDiff ℝ ∞ (fun y => ∑ j, k i j*(u i y*u j y)) :=
    ContDiff.sum (fun j _ => hScale i j)
  have hApply : Lop A (lowBandMajorant r u) x =
      ∑ i, ∑ j, k i j * (u i x * Lop A (u j) x + u j x * Lop A (u i) x -
        2*B (d i) (d j)) := by
    change Lop A (fun y => ∑ i, ∑ j, k i j * (u i y*u j y)) x = _
    rw [stress_generator_finset_sum A _ _ hSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [stress_generator_finset_sum A _ _ (hScale i)]
    apply Finset.sum_congr rfl
    intro j _
    change Lop A (k i j • (u i * u j)) x = _
    have hU : ContDiff ℝ ∞ (u i*u j) := (hu i).mul (hu j)
    rw [stress_generator_scale hU, Pi.smul_apply, smul_eq_mul,
      stress_generator_product (hu i) (hu j) x hA]
    rfl
  have hSplit : Lop A (lowBandMajorant r u) x - bandGeneratorError A r u x =
      (3/4)*geometricBandForm r z w + (3/4)*geometricBandForm r w z -
        2*(∑ i, ∑ j, k i j * B (d i) (d j)) := by
    rw [hApply,bandGeneratorError,← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, ∑ j, ((3/4)*(k i j*(z i*w j)) + (3/4)*(k i j*(w i*z j)) -
          2*(k i j * B (d i) (d j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [z,w,k,bandEigenResidual]
        ring
      _ = _ := by simp only [geometricBandForm, k, Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hLe : Lop A (lowBandMajorant r u) x - bandGeneratorError A r u x ≤
      (3/2)*lowBandMajorant r u x := by
    rw [hSplit, ← geometricBandForm_symm r z w]
    have hCross := geometricBandForm_shift_cross_le r z hr₀ hr₁
    change (3/4)*geometricBandForm r z w + (3/4)*geometricBandForm r z w -
      2*(∑ i, ∑ j, k i j * B (d i) (d j)) ≤ (3/2)*geometricBandForm r z z
    change geometricBandForm r z w ≤ geometricBandForm r z z at hCross
    linarith only [hCross,hGrad]
  linarith only [hLe]


end YauGap.Selection
