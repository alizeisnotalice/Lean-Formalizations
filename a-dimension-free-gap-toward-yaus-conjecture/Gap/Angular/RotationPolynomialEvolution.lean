module

public import Gap.Angular.RotationMomentEvolution

open MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)

theorem rotationLaplacian_add (b : OrthonormalBasis ι ℝ H) (n : ℝ) {F G : Γ → ℝ}
    (hF : F ∈ RotationPolynomial b) (hG : G ∈ RotationPolynomial b) :
    rotationLaplacian b n (F+G) = rotationLaplacian b n F + rotationLaplacian b n G := by
  funext g
  have he (p : ι × ι) : deriv ((F+G) ∘ rotationPath b p g) =
      deriv (F ∘ rotationPath b p g) + deriv (G ∘ rotationPath b p g) := by
    funext r
    exact deriv_add ((rotationPolynomial_regular b hF).2 p g |>.1 r)
      ((rotationPolynomial_regular b hG).2 p g |>.1 r)
  have hh (p : ι × ι) : deriv (deriv ((F+G) ∘ rotationPath b p g)) 0 =
      deriv (deriv (F ∘ rotationPath b p g)) 0 + deriv (deriv (G ∘ rotationPath b p g)) 0 := by
    rw [he]
    exact deriv_add ((rotationPolynomial_regular b hF).2 p g |>.2 0)
      ((rotationPolynomial_regular b hG).2 p g |>.2 0)
  simp only [rotationLaplacian,hh,Finset.sum_add_distrib,mul_add,Pi.add_apply]

theorem rotationLaplacian_smul (b : OrthonormalBasis ι ℝ H) (n c : ℝ) {F : Γ → ℝ}
    (hF : F ∈ RotationPolynomial b) :
    rotationLaplacian b n (c • F) = c • rotationLaplacian b n F := by
  funext g
  have he (p : ι × ι) : deriv ((c • F) ∘ rotationPath b p g) = c • deriv (F ∘ rotationPath b p g) := by
    funext r
    exact deriv_const_mul c ((rotationPolynomial_regular b hF).2 p g |>.1 r)
  have hh (p : ι × ι) : deriv (deriv ((c • F) ∘ rotationPath b p g)) 0 =
      c * deriv (deriv (F ∘ rotationPath b p g)) 0 := by
    rw [he]
    exact deriv_const_mul c ((rotationPolynomial_regular b hF).2 p g |>.2 0)
  simp only [rotationLaplacian,hh, ← Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  ring

theorem rotationLaplacian_zero (b : OrthonormalBasis ι ℝ H) (n : ℝ) :
    rotationLaplacian b n (0 : Γ → ℝ) = 0 := by
  funext g
  simp [rotationLaplacian,Function.comp_def]

theorem rotationLaplacian_mem_polynomial (b : OrthonormalBasis ι ℝ H) (n : ℝ) {F : Γ → ℝ}
    (hF : F ∈ RotationPolynomial b) : rotationLaplacian b n F ∈ RotationPolynomial b := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hf
    let M := l.comp ((ContinuousLinearMap.mul ℝ (Matrix (Fin k → ι) (Fin k → ι) ℝ))
      (representedRotationGenerator b n k))
    have he : rotationLaplacian b n (fun g ↦ l (rotationMomentRepresentation b k g)) =
        fun g ↦ M (rotationMomentRepresentation b k g) :=
      funext (rotationLaplacian_coeff b k l n)
    rw [he]
    exact rotationPolynomial_coeff b k M
  | zero => rw [rotationLaplacian_zero]; exact Submodule.zero_mem _
  | add F G hF hG IH JH =>
    rw [rotationLaplacian_add b n hF hG]
    exact Submodule.add_mem _ IH JH
  | smul c F hF IH =>
    rw [rotationLaplacian_smul b n c hF]
    exact Submodule.smul_mem _ c IH

theorem rotationMoment_add (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n) {F G : Γ → ℝ}
    (hF : F ∈ RotationPolynomial b) (hG : G ∈ RotationPolynomial b) :
    rotationMoment b hn (F+G) = rotationMoment b hn F + rotationMoment b hn G := by
  funext t
  have hi {f : Γ → ℝ} (hf : Continuous f) :
      Integrable f (rotationHeatProbability b n hn (Real.toNNReal t) : Measure Γ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_add (hi (rotationPolynomial_regular b hF).1) (hi (rotationPolynomial_regular b hG).1)

theorem rotationMoment_const_mul (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n) (c : ℝ)
    (F : Γ → ℝ) :
    rotationMoment b hn (c • F) = c • rotationMoment b hn F := by
  funext t
  exact integral_const_mul c F

/-- The true probability semigroup differentiates every rotation polynomial
with the coordinate-plane Casimir as its generator. -/
theorem rotationMoment_hasDerivWithinAt (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n)
    {F : Γ → ℝ} (hF : F ∈ RotationPolynomial b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (rotationMoment b hn F)
      (rotationMoment b hn (rotationLaplacian b n F) t) (Ici 0) t := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,l⟩,rfl⟩ := hf
    exact rotationMoment_hasDerivWithinAt_coeff b k l hn ht
  | zero =>
    rw [rotationLaplacian_zero]
    have he : rotationMoment b hn (0 : Γ → ℝ) = 0 := by
      funext x
      simp [rotationMoment]
    rw [he]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  | add F G hF hG IH JH =>
    rw [rotationLaplacian_add b n hF hG, rotationMoment_add b hn hF hG,
      rotationMoment_add b hn (rotationLaplacian_mem_polynomial b n hF)
        (rotationLaplacian_mem_polynomial b n hG)]
    exact IH.add JH
  | smul c F hF IH =>
    rw [rotationLaplacian_smul b n c hF, rotationMoment_const_mul b hn,
      rotationMoment_const_mul b hn]
    exact IH.const_mul c

end YauGap
