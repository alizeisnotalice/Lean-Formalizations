module

public import Mathlib

@[expose] public section

namespace R493
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
abbrev DVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev DInput (n : ℕ) := DVec n → ℂ

/-- Actual Fourier bilinear duality, directly via Mathlib's Fubini theorem. -/
lemma actual_fourier_bilinear {n : ℕ} {f g : DInput n} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have he : (innerₗ (DVec n)).flip = innerₗ (DVec n) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (DVec n)) Real.continuous_fourierChar continuous_inner hf hg
  simpa [FourierTransform.fourier,Real.instFourierTransform,he,smul_eq_mul] using h

lemma actual_fourier_conj_inverse {n : ℕ} (g : DInput n) (x : DVec n) :
    𝓕 (fun ξ => star (g ξ)) x = star (𝓕⁻ g x) := by
  rw [Real.fourier_eq', Real.fourierInv_eq']
  change (∫ ξ, Complex.exp (↑(-2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • star (g ξ)) =
    (starRingEnd ℂ) (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • g ξ)
  rw [← integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul, ← Complex.exp_conj, Complex.conj_I, map_ofNat]

/-- The genuine Mathlib L² Fourier space. -/
abbrev ActualL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (DVec n))

/-- The standard Schwartz embedding, unchanged. -/
def schwartzEmbed (n : ℕ) : 𝓢(DVec n, ℂ) →L[ℂ] ActualL2 n :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

/-- Mathlib's now-available density theorem for the same Schwartz embedding. -/
theorem actualSchwartz_dense {n : ℕ} :
    DenseRange (fun f : 𝓢(DVec n, ℂ) => f.toLp 2 volume) := by
  have he : (fun f : 𝓢(DVec n, ℂ) => f.toLp 2 volume) = (SchwartzMap.toLpCLM ℝ ℂ 2 volume : 𝓢(DVec n, ℂ) → ActualL2 n) := by
    funext f
    exact SchwartzMap.toLpCLM_apply.symm
  rw [he]
  exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- The genuine Mathlib L² Fourier isometric equivalence, defined by completion
of the Schwartz Fourier transform. Replaces the equivalent construction in Lean 4.20. -/
def actualFourierL2 (n : ℕ) : ActualL2 n ≃ₗᵢ[ℂ] ActualL2 n :=
  MeasureTheory.Lp.fourierTransformₗᵢ (DVec n) ℂ

def actualFourierL2CLM (n : ℕ) : ActualL2 n →L[ℂ] ActualL2 n :=
  (actualFourierL2 n).toContinuousLinearEquiv.toContinuousLinearMap

theorem actualFourierL2_on_schwartz {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    actualFourierL2 n (schwartzEmbed n f) =
      schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f) := by
  exact SchwartzMap.toLp_fourier_eq f

/-- Smooth compactly supported input as an actual Schwartz function. -/
def actualSchwartzOfCompact {n : ℕ} (f : DInput n)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(DVec n, ℂ) :=
  hcs.toSchwartzMap hf

def schwartzRange (n : ℕ) : Submodule ℂ (ActualL2 n) :=
  LinearMap.range (schwartzEmbed n).toLinearMap

lemma schwartzRange_dense (n : ℕ) :
    DenseRange (schwartzRange n).subtypeL := by
  have hr : Set.range (schwartzRange n).subtypeL = Set.range (schwartzEmbed n) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · rintro ⟨f,rfl⟩
      exact ⟨⟨schwartzEmbed n f,⟨f,rfl⟩⟩,rfl⟩
  change Dense (Set.range (schwartzRange n).subtypeL)
  rw [hr]
  exact actualSchwartz_dense


end
end R493
