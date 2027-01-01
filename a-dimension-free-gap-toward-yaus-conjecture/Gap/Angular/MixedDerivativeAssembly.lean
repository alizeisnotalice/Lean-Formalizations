module

public import Gap.Angular.MixedPolarization
public import Gap.Core.Round

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

/-- The nonnegative auxiliary defect is uniformly bounded once the resolvent
and negative-norm test estimates give the stated square-root growth. -/
theorem mixed_aux_defect_uniform {D C : ℝ} (hD : 0 ≤ D)
    (hgrowth : D ≤ C * (1 + Real.sqrt D)) : D ≤ 2 * C + C^2 := by
  nlinarith only [hgrowth, Real.sq_sqrt hD, sq_nonneg (Real.sqrt D - C)]

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

/-- A smooth common test against a genuine ambient representation of a
round one-form. The stress acts on the tangent round gradient. -/
noncomputable def mixedStressPair (τ : Measure (Amb n)) (A : Amb n → End n)
    (a : Amb n → ℝ) (α : Amb n → Amb n) : ℝ :=
  ∫ x, ⟪A x (gradS a x), α x⟫ ∂τ

noncomputable def mixedRoundPair (a : Amb n → ℝ) (α : Amb n → Amb n) : ℝ :=
  ∫ x, ⟪gradS a x, α x⟫ ∂round n

/-- Exact error decomposition for the mixed-derivative identity after the
Hodge decomposition and scalar Poisson identity. The three remaining terms
are the stress response difference, the co-closed negative-norm test and
the polarized defect. -/
theorem mixedDerivative_decompose {a b u : Amb n → ℝ} {α η : Amb n → Amb n}
    {s Bbu : ℝ}
    (hHodge : α = gradS u + η)
    (hDivFree : mixedRoundPair a η = 0)
    (hPoisson : mixedStressPair τ A b (gradS u) = Bbu + (s/2) * mixedRoundPair a (gradS u))
    (hIu : Integrable (fun x ↦ ⟪A x (gradS b x), gradS u x⟫) τ)
    (hIe : Integrable (fun x ↦ ⟪A x (gradS b x), η x⟫) τ)
    (hRu : Integrable (fun x ↦ ⟪gradS a x, gradS u x⟫) (round n))
    (hRe : Integrable (fun x ↦ ⟪gradS a x, η x⟫) (round n)) :
    mixedStressPair τ A a α - (s/2) * mixedRoundPair a α =
      (mixedStressPair τ A a α - mixedStressPair τ A b α) +
      mixedStressPair τ A b η + Bbu := by
  have hR : mixedRoundPair a α = mixedRoundPair a (gradS u) + mixedRoundPair a η := by
    unfold mixedRoundPair
    rw [hHodge]
    simp only [Pi.add_apply, inner_add_right]
    exact integral_add hRu hRe
  have hE : mixedStressPair τ A b α = mixedStressPair τ A b (gradS u) + mixedStressPair τ A b η := by
    unfold mixedStressPair
    rw [hHodge]
    simp only [Pi.add_apply, inner_add_right]
    exact integral_add hIu hIe
  rw [hPoisson] at hE
  rw [hDivFree, add_zero] at hR
  rw [hR, hE]
  ring

end YauGap
