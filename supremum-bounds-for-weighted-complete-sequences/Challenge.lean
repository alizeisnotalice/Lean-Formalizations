module

public import Mathlib

/-!
# Supremum Bounds for Weighted Complete Sequences

Statement of the paper by Yibo Peng, Haotian Tang and Zhihao Zheng.
Throughout, Lean index `n` represents paper index `n + 1`, including for tail labels.
The parameter `𝕜` covers both real and complex scalars. Mathlib's inner product is
linear in its second variable, so the paper's ⟨x, fₙ⟩ is `inner 𝕜 (f n) x`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace R368

universe u

variable (𝕜 : Type*) [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- The closed linear span of the sequence is the whole space. -/
def IsCompleteSequence (f : ℕ → H) : Prop :=
  (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤

/-- Closed span of the vectors with indices at least `m`, i.e. paper tail H_{m+1}. -/
def tailSpace (f : ℕ → H) (m : ℕ) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (f '' Set.Ici m)).topologicalClosure

/-- The extended supremum of the weighted absolute coefficients. -/
def coeffSup (f : ℕ → H) (w : ℕ → ℝ) (x : H) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (w n * ‖inner 𝕜 (f n) x‖)

/-- The coefficient domain D∞ consists of the vectors with finite weighted supremum. -/
def coeffDomain (f : ℕ → H) (w : ℕ → ℝ) : Set H :=
  {x | coeffSup 𝕜 f w x < ⊤}

/-- The nth vector term of the reconstruction series, with real weight and scalar coefficient. -/
def synthTerm (f : ℕ → H) (w : ℕ → ℝ) (u : ℕ → H) (x : H) (n : ℕ) : H :=
  ((w n : 𝕜) * inner 𝕜 (f n) x) • u n

/-- The conclusions (1.2) and (1.3) of Theorem 1.1 for given weights and synthesis vectors.
Absolute convergence and the value of the sum are both required on D∞. -/
def Reconstructs (f : ℕ → H) (A : ℝ) (w : ℕ → ℝ) (u : ℕ → H) : Prop :=
  (∀ x : H, ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤ coeffSup 𝕜 f w x) ∧
  Summable (fun n => ‖u n‖) ∧ (∑' n, ‖u n‖) ≤ (Real.sqrt A)⁻¹ ∧
  ∀ x ∈ coeffDomain 𝕜 f w,
    Summable (fun n => ‖synthTerm 𝕜 f w u x n‖) ∧ HasSum (synthTerm 𝕜 f w u x) x

variable [CompleteSpace H]

/-- Theorem 1.1, including the quantitative remainder (4.2) for the same witnesses.
The sum at N = 0 is empty. -/
theorem weighted_complete_sequence (f : ℕ → H) (hf : IsCompleteSequence 𝕜 f)
    (A : ℝ) (hA : 0 < A) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) :
    ∃ (w : ℕ → ℝ) (u : ℕ → H), (∀ n, η n ≤ w n) ∧ Reconstructs 𝕜 f A w u ∧
      ∀ x ∈ coeffDomain 𝕜 f w, ∀ N : ℕ,
        ‖x - ∑ n ∈ Finset.range N, synthTerm 𝕜 f w u x n‖ ≤
          ((2 : ℝ) ^ N)⁻¹ * (Real.sqrt A)⁻¹ * (coeffSup 𝕜 f w x).toReal := by
  sorry

/-- Lemma 2.1. A complete orthonormal family with at most two vectors per tail label.
The type of indices can be empty or finite. -/
theorem tail_orthonormal_basis (f : ℕ → H) (hf : IsCompleteSequence 𝕜 f) :
    ∃ (I : Type) (b : I → H) (s : I → ℕ), Orthonormal 𝕜 b ∧
      (Submodule.span 𝕜 (Set.range b)).topologicalClosure = ⊤ ∧
      (∀ k, b k ∈ tailSpace 𝕜 f (s k)) ∧
      ∀ m : ℕ, Set.encard {k : I | s k = m} ≤ 2 := by
  sorry

/-- Proposition 5.1. A Banach space B identifies linearly and isometrically with D∞
equipped with its coefficient norm. The corresponding inclusion into H is compact. -/
theorem compact_coefficient_domain (f : ℕ → H) (hf : IsCompleteSequence 𝕜 f)
    (A : ℝ) (hA : 0 < A) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (u : ℕ → H)
    (hrec : Reconstructs 𝕜 f A w u) :
    ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace 𝕜 B) (_ : CompleteSpace B)
      (i : B →L[𝕜] H), Function.Injective i ∧ Set.range i = coeffDomain 𝕜 f w ∧
        (∀ y : B, ENNReal.ofReal ‖y‖ = coeffSup 𝕜 f w (i y)) ∧ IsCompactOperator i := by
  sorry

end R368

end
