module

public import Gap.Angular.BorelRankThreePrimitive
public import Gap.Angular.W16FullSum

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ}

/-- At each outer time the physical dyadic trajectories have finite support.
Their full weak sum therefore preserves the exact test pairing and its
measurability without a common finite support in time. -/
theorem rankThreeTrajectory_tsum_borel {z : ℝ → ℝ}
    (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (z r))
    (hY : ∀ j F, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (z r) F⟫_ℝ))
    (hFin : ∀ r, ∃ I : Finset ℤ, ∀ j ∉ I, Y j r = 0) (F : SmoothRankThreeFields n) :
    Measurable (fun r ↦ ⟪∑' j,Y j r,rankThreeSobolevJet n (z r) F⟫_ℝ) := by
  have hEq (r : ℝ) : ⟪∑' j,Y j r,rankThreeSobolevJet n (z r) F⟫_ℝ =
      ∑' j,⟪Y j r,rankThreeSobolevJet n (z r) F⟫_ℝ := by
    obtain ⟨I,hI⟩ := hFin r
    have he : (∑' j,Y j r) = ∑ j ∈ I,Y j r := tsum_eq_sum hI
    rw [he,sum_inner]
    symm
    exact tsum_eq_sum fun j hj ↦ by rw [hI j hj,inner_zero_left]
  simpa only [hEq] using (Measurable.tsum fun j ↦ hY j F)

/-- A pointwise finite family recovers the full dual pairing, and its
Mellin absolute value is bounded by the uniform bound for all partial sums. -/
theorem weak_rankThree_full_mellin_bound (hn : 0 < n) (ν : Measure ℝ) [SFinite ν]
    {L : ℝ → ℝ → ℝ} (hLm : Measurable (Function.uncurry L)) (hL : ∀ z r, 0 ≤ L z r)
    (Y₃ Y₁ : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
    (Z₃ Z₁ : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
    (hY₃ : ∀ j F, Measurable (fun r ↦ ⟪Y₃ j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
    (hY₁ : ∀ j F, Measurable (fun r ↦ ⟪Y₁ j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
    (hZ₃ : ∀ F, Measurable (fun r ↦ ⟪Z₃ r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
    (hZ₁ : ∀ F, Measurable (fun r ↦ ⟪Z₁ r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
    (hFin : ∀ r, ∃ I : Finset ℤ, ∀ j ∉ I, Y₃ j r = 0 ∧ Y₁ j r = 0)
    {K : ℝ} (hK : 0 ≤ K) :
    let f j z r := |⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₃ r)⟫_ℝ|+
      |⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₁ r)⟫_ℝ|
    let g z r := |⟪∑' j,Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₃ r)⟫_ℝ|+
      |⟪∑' j,Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₁ r)⟫_ℝ|
    (∀ B : Finset ℤ, (∀ z > 1, Integrable (fun r ↦ ∑ j ∈ B,f j z r) ν) ∧
      IntegrableOn (fun z ↦ (96/z^97)*(∫ r,∑ j ∈ B,f j z r ∂ν)) (Ioi 1) ∧
      (∫ z in Ioi 1,(96/z^97)*(∫ r,∑ j ∈ B,f j z r ∂ν)) ≤ K) →
    Integrable (fun z : ℝ × ℝ ↦ (96/z.1^97)*g z.1 z.2) ((volume.restrict (Ioi (1:ℝ))).prod ν) ∧
    IntegrableOn (fun z ↦ (96/z^97)*(∫ r,g z r ∂ν)) (Ioi 1) ∧
      (∫ z in Ioi 1,(96/z^97)*(∫ r,g z r ∂ν)) ≤ K := by
  dsimp only
  intro hFinite
  let f j z r := |⟪Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₃ r)⟫_ℝ|+
    |⟪Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₁ r)⟫_ℝ|
  let g z r := |⟪∑' j,Y₃ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₃ r)⟫_ℝ|+
    |⟪∑' j,Y₁ j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) (hL z r) (Z₁ r)⟫_ℝ|
  have hM (Y Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
      (hY : ∀ F, Measurable (fun r ↦ ⟪Y r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ))
      (hZ : ∀ F, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) :
      Measurable (fun z : ℝ × ℝ ↦ |⟪Y z.2,rankThreeDistributionPrimitive hn (Real.exp_pos z.2) (hL z.1 z.2) (Z z.2)⟫_ℝ|) :=
    continuous_abs.measurable.comp (rankThreePrimitive_pair_borel hn hLm (fun z ↦ hL z.1 z.2)
      (fun z ↦ Real.exp_pos z.2) (fun z ↦ Y z.2) (fun z ↦ Z z.2)
        (fun F ↦ (hY F).comp measurable_snd) (fun F ↦ (hZ F).comp measurable_snd))
  have hf (j : ℤ) : Measurable (Function.uncurry (f j)) := (hM (Y₃ j) Z₃ (hY₃ j) hZ₃).add (hM (Y₁ j) Z₁ (hY₁ j) hZ₁)
  have hg : Measurable (Function.uncurry g) :=
    (hM (fun r ↦ ∑' j,Y₃ j r) Z₃ (rankThreeTrajectory_tsum_borel Y₃ hY₃
      (fun r ↦ (hFin r).imp (fun _ h j hj ↦ (h j hj).1))) hZ₃).add
    (hM (fun r ↦ ∑' j,Y₁ j r) Z₁ (rankThreeTrajectory_tsum_borel Y₁ hY₁
      (fun r ↦ (hFin r).imp (fun _ h j hj ↦ (h j hj).2))) hZ₁)
  have hFull (z : ℝ) (_ : 1 < z) : ∀ᵐ r ∂ν, ∃ B, g z r ≤ ∑ j ∈ B,f j z r := ae_of_all _ fun r ↦ by
    obtain ⟨I,hI⟩ := hFin r
    refine ⟨I,?_⟩
    have hS₃ : (∑' j,Y₃ j r) = ∑ j ∈ I,Y₃ j r := tsum_eq_sum (fun j hj ↦ (hI j hj).1)
    have hS₁ : (∑' j,Y₁ j r) = ∑ j ∈ I,Y₁ j r := tsum_eq_sum (fun j hj ↦ (hI j hj).2)
    unfold g f
    rw [hS₃,hS₁,sum_inner,sum_inner,Finset.sum_add_distrib]
    exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
  exact full_positive_mellin_sum_bound ν f g hf hg (fun _ _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hFull K hK hFinite

end YauGap.Geometry
