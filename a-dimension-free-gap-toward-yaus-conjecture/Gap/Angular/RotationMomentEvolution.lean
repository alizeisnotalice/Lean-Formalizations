module

public import Gap.Angular.RoundRotationHeat

open MeasureTheory NormedSpace Set
open scoped Topology Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)
local notation "Mat" k => Matrix (Fin k → ι) (Fin k → ι) ℝ

noncomputable def rotationPath
    (b : OrthonormalBasis ι ℝ H) (p : ι × ι) (g : Γ) (s : ℝ) : Γ :=
  coordinateRotation (b p.1) (b p.2) s * g

noncomputable def rotationLaplacian (b : OrthonormalBasis ι ℝ H) (n : ℝ) (F : Γ → ℝ) (g : Γ) : ℝ :=
  (1 / (2 * n)) * ∑ p : ι × ι, deriv (deriv (F ∘ rotationPath b p g)) 0

noncomputable def rotationMoment (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n)
    (F : Γ → ℝ) (t : ℝ) : ℝ :=
  ∫ g, F g ∂(rotationHeatProbability b n hn (Real.toNNReal t) : Measure Γ)

noncomputable def RotationPolynomial (b : OrthonormalBasis ι ℝ H) : Submodule ℝ (Γ → ℝ) :=
  Submodule.span ℝ (Set.range (fun c : Σ k : ℕ, (Mat k) →L[ℝ] ℝ ↦ fun g ↦
    c.2 (rotationMomentRepresentation b c.1 g)))

theorem rotationPolynomial_coeff (b : OrthonormalBasis ι ℝ H) (k : ℕ) (l : (Mat k) →L[ℝ] ℝ) :
    (fun g ↦ l (rotationMomentRepresentation b k g)) ∈ RotationPolynomial b :=
  Submodule.subset_span ⟨⟨k,l⟩,rfl⟩

section Coefficient

variable (b : OrthonormalBasis ι ℝ H) (k : ℕ) (l : Matrix (Fin k → ι) (Fin k → ι) ℝ →L[ℝ] ℝ)
noncomputable local instance : NormedAlgebra ℚ (Matrix (Fin k → ι) (Fin k → ι) ℝ) :=
  .restrictScalars ℚ ℝ (Matrix (Fin k → ι) (Fin k → ι) ℝ)

theorem hasDerivAt_rotationCoeff_path (p : ι × ι) (g : Γ) (s : ℝ) :
    HasDerivAt ((l ∘ (rotationMomentRepresentation b k)) ∘ rotationPath b p g)
      (l ((exp (s • coordinateMomentGenerator b k (b p.1) (b p.2)) *
        coordinateMomentGenerator b k (b p.1) (b p.2)) * rotationMomentRepresentation b k g)) s := by
  have he : ((l ∘ (rotationMomentRepresentation b k)) ∘ rotationPath b p g) =
      fun r ↦ l (exp (r • coordinateMomentGenerator b k (b p.1) (b p.2)) * (rotationMomentRepresentation b k) g) := by
    funext r
    simp only [Function.comp_def, rotationPath, map_mul, coordinateRotation_moment_exp]
  rw [he]
  exact l.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_exp_smul_const _ s).mul_const ((rotationMomentRepresentation b k) g))

theorem hasDerivAt_deriv_rotationCoeff_path (p : ι × ι) (g : Γ) (s : ℝ) :
    HasDerivAt (deriv ((l ∘ (rotationMomentRepresentation b k)) ∘ rotationPath b p g))
      (l (((exp (s • coordinateMomentGenerator b k (b p.1) (b p.2)) *
        coordinateMomentGenerator b k (b p.1) (b p.2)) * coordinateMomentGenerator b k (b p.1) (b p.2)) *
      rotationMomentRepresentation b k g)) s := by
  let D := coordinateMomentGenerator b k (b p.1) (b p.2)
  have he : deriv ((l ∘ (rotationMomentRepresentation b k)) ∘ rotationPath b p g) = fun r ↦ l ((exp (r • D) * D) * (rotationMomentRepresentation b k) g) :=
    funext (fun r ↦ (hasDerivAt_rotationCoeff_path b k l p g r).deriv)
  rw [he]
  exact l.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_exp_smul_const D s).mul_const D).mul_const ((rotationMomentRepresentation b k) g))

theorem rotationLaplacian_coeff (n : ℝ) (g : Γ) :
    rotationLaplacian b n (l ∘ (rotationMomentRepresentation b k)) g = l (representedRotationGenerator b n k * (rotationMomentRepresentation b k) g) := by
  have hd (p : ι × ι) : deriv (deriv ((l ∘ (rotationMomentRepresentation b k)) ∘ rotationPath b p g)) 0 =
      l ((coordinateMomentGenerator b k (b p.1) (b p.2))^2 * (rotationMomentRepresentation b k) g) := by
    simpa only [zero_smul, exp_zero, one_mul, pow_two] using
      (hasDerivAt_deriv_rotationCoeff_path b k l p g 0).deriv
  simp only [rotationLaplacian, hd, representedRotationGenerator, smul_mul_assoc, map_smul,
    smul_eq_mul, Finset.sum_mul, map_sum]

theorem rotationMoment_hasDerivWithinAt_coeff {n : ℝ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (rotationMoment b hn (l ∘ (rotationMomentRepresentation b k)))
      (rotationMoment b hn (rotationLaplacian b n (l ∘ (rotationMomentRepresentation b k))) t) (Ici 0) t := by
  let D := representedRotationGenerator b n k
  have hi (s : ℝ) : Integrable (fun g ↦ (rotationMomentRepresentation b k) g)
      (rotationHeatProbability b n hn (Real.toNNReal s) : Measure Γ) :=
    (continuous_rotationMomentRepresentation b k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (s : ℝ) (hs : 0 ≤ s) : rotationMoment b hn (l ∘ (rotationMomentRepresentation b k)) s = l (exp (s • D)) := by
    rw [rotationMoment, Function.comp_def, l.integral_comp_comm (hi s), rotationHeatProbability_moment,
      Real.coe_toNNReal _ hs]
  have hL : rotationMoment b hn (rotationLaplacian b n (l ∘ (rotationMomentRepresentation b k))) t =
      l (D * exp (t • D)) := by
    let M := l.comp ((ContinuousLinearMap.mul ℝ (Mat k)) D)
    have hM : rotationLaplacian b n (l ∘ (rotationMomentRepresentation b k)) = M ∘ (rotationMomentRepresentation b k) :=
      funext (rotationLaplacian_coeff b k l n)
    rw [hM, rotationMoment, Function.comp_def, M.integral_comp_comm (hi t), rotationHeatProbability_moment,
      Real.coe_toNNReal _ ht]
    rfl
  rw [hL, (Commute.refl D).smul_right t |>.exp_right |>.eq]
  have hh := (l.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const D t)).hasDerivWithinAt (s := Ici (0 : ℝ))
  exact hh.congr (fun s hs ↦ he s hs) (he t ht)

end Coefficient

theorem rotationPolynomial_regular (b : OrthonormalBasis ι ℝ H) {F : Γ → ℝ}
    (hF : F ∈ RotationPolynomial b) :
    Continuous F ∧ ∀ p g, Differentiable ℝ (F ∘ rotationPath b p g) ∧
      Differentiable ℝ (deriv (F ∘ rotationPath b p g)) := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hf
    refine ⟨l.continuous.comp (continuous_rotationMomentRepresentation b k), fun p g ↦ ⟨?_,?_⟩⟩
    · exact fun s ↦ (hasDerivAt_rotationCoeff_path b k l p g s).differentiableAt
    · exact fun s ↦ (hasDerivAt_deriv_rotationCoeff_path b k l p g s).differentiableAt
  | zero => exact ⟨continuous_const, fun _ _ ↦ ⟨differentiable_const _, by simpa using differentiable_const (0 : ℝ)⟩⟩
  | add F G _ _ hF hG =>
    refine ⟨hF.1.add hG.1, fun p g ↦ ?_⟩
    obtain ⟨hF1,hF2⟩ := hF.2 p g
    obtain ⟨hG1,hG2⟩ := hG.2 p g
    have he : deriv ((F+G) ∘ rotationPath b p g) =
        deriv (F ∘ rotationPath b p g) + deriv (G ∘ rotationPath b p g) :=
      funext fun r ↦ deriv_add (hF1 r) (hG1 r)
    exact ⟨hF1.add hG1, he ▸ hF2.add hG2⟩
  | smul c F _ hF =>
    refine ⟨hF.1.const_mul _, fun p g ↦ ?_⟩
    obtain ⟨hF1,hF2⟩ := hF.2 p g
    have he : deriv ((c • F) ∘ rotationPath b p g) =
        c • deriv (F ∘ rotationPath b p g) :=
      funext fun r ↦ deriv_const_mul _ (hF1 r)
    exact ⟨hF1.const_mul _, he ▸ hF2.const_mul _⟩

end YauGap
