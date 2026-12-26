module

public import Mathlib
public import GenericDomain

/-!
# Supremum Bounds for Weighted Complete Sequences

Formalization by Zhihao Zheng of the paper by Yibo Peng, Haotian Tang and Zhihao Zheng.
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
  obtain ⟨D⟩ := exists_weightedReconData (𝕜 := 𝕜) f hf hA hη
  have hw : ∀ n, 0 ≤ D.w n := fun n => (D.w_pos n).le
  have hmem (x : H) (hx : x ∈ coeffDomain 𝕜 f D.w) :
      inCoeffDomain (𝕜 := 𝕜) f D.w x :=
    (inCoeffDomain_iff_extended_finite (𝕜 := 𝕜) f D.w hw x).2 hx
  refine ⟨D.w, D.u, D.eta_le_w, ?_, ?_⟩
  · unfold Reconstructs
    refine ⟨D.sup_lower_bound, D.summable_norm_u, D.tsum_norm_u_le, ?_⟩
    intro x hx
    exact ⟨D.summable_norm_recon x (hmem x hx), D.hasSum_recon x (hmem x hx)⟩
  · intro x hx N
    have hnorm : (coeffSup 𝕜 f D.w x).toReal = coeffNorm (𝕜 := 𝕜) f D.w x := by
      unfold coeffSup
      rw [← coeffNorm_ofReal_eq_extended (𝕜 := 𝕜) f D.w hw x (hmem x hx),
        ENNReal.toReal_ofReal (coeffNorm_nonneg f D.w hw x (hmem x hx))]
    rw [hnorm, ← inv_pow, ← one_div (2 : ℝ)]
    exact D.recon_error_le x (hmem x hx) N

/-- Lemma 2.1. A complete orthonormal family with at most two vectors per tail label.
The type of indices can be empty or finite. -/
theorem tail_orthonormal_basis (f : ℕ → H) (hf : IsCompleteSequence 𝕜 f) :
    ∃ (I : Type) (b : I → H) (s : I → ℕ), Orthonormal 𝕜 b ∧
      (Submodule.span 𝕜 (Set.range b)).topologicalClosure = ⊤ ∧
      (∀ k, b k ∈ tailSpace 𝕜 f (s k)) ∧
      ∀ m : ℕ, Set.encard {k : I | s k = m} ≤ 2 := by
  obtain ⟨B⟩ := exists_tailAdaptedBasis (𝕜 := 𝕜) f hf
  refine ⟨B.I, B.basis, B.label, B.basis.orthonormal, B.basis.dense_span, B.mem_tail, ?_⟩
  intro m
  have hfiber : {k : B.I | B.label k = m} = (B.labelFiber m : Set B.I) :=
    Set.ext fun k => (B.mem_labelFiber m k).symm
  rw [hfiber, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast B.card_labelFiber_le m

/-- Proposition 5.1. A Banach space B identifies linearly and isometrically with D∞
equipped with its coefficient norm. The corresponding inclusion into H is compact. -/
theorem compact_coefficient_domain (f : ℕ → H) (hf : IsCompleteSequence 𝕜 f)
    (A : ℝ) (hA : 0 < A) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (u : ℕ → H)
    (hrec : Reconstructs 𝕜 f A w u) :
    ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace 𝕜 B) (_ : CompleteSpace B)
      (i : B →L[𝕜] H), Function.Injective i ∧ Set.range i = coeffDomain 𝕜 f w ∧
        (∀ y : B, ENNReal.ofReal ‖y‖ = coeffSup 𝕜 f w (i y)) ∧ IsCompactOperator i := by
  have hw' : ∀ n, 0 ≤ w n := fun n => (hw n).le
  have hmem (x : H) : inCoeffDomain (𝕜 := 𝕜) f w x ↔ x ∈ coeffDomain 𝕜 f w :=
    inCoeffDomain_iff_extended_finite (𝕜 := 𝕜) f w hw' x
  have hlower {x : H} (hx : inCoeffDomain (𝕜 := 𝕜) f w x) :
      Real.sqrt A * ‖x‖ ≤ coeffNorm (𝕜 := 𝕜) f w x := by
    apply (ENNReal.ofReal_le_ofReal_iff (coeffNorm_nonneg f w hw' x hx)).mp
    rw [coeffNorm_ofReal_eq_extended (𝕜 := 𝕜) f w hw' x hx]
    exact hrec.1 x
  let D : GenericReconData (𝕜 := 𝕜) f A :=
    { w := w
      u := u
      w_pos := hw
      real_sup_lower_bound := hlower
      summable_norm_u := hrec.2.1
      hasSum_recon := fun x hx => (hrec.2.2.2 x ((hmem x).1 hx)).2 }
  letI : NormedAddCommGroup (GenericDomain D) :=
    NormedAddCommGroup.ofCore (GenericDomain.core (D := D) hA)
  letI : NormedSpace 𝕜 (GenericDomain D) :=
    NormedSpace.ofCore (GenericDomain.core (D := D) hA)
  obtain ⟨hc, i, hi, _, hk⟩ := genericDomain_banach_and_compact D hA
  refine ⟨GenericDomain D, inferInstance, inferInstance, hc, i, ?_, ?_, ?_, hk⟩
  · intro x y hxy
    apply GenericDomain.ext
    exact (hi x).symm.trans (hxy.trans (hi y))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hi y]
      exact (hmem y.val).1 y.mem
    · intro hx
      exact ⟨⟨x, (hmem x).2 hx⟩, hi _⟩
  · intro y
    rw [hi y]
    exact coeffNorm_ofReal_eq_extended (𝕜 := 𝕜) f w hw' y.val y.mem

end R368

end
