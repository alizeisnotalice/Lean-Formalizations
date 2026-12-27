module

public import Mathlib
public import R193.ActualPublicV3

/-! # Sharp Constants in the Carbery–Wright Inequality

Independent statement targets for Hexagon 2612.07286v3.
The parameter n = 0 denotes the log-concave class in all dimensions.
For n > 0 it denotes normalized convex volume in precisely dimension n. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PalomarR193

/-- Real coordinates for the domain of a polynomial. -/
abbrev Domain (d : ℕ) := Fin d → ℝ

/-- The Minkowski convex combination of two sets. -/
def mix {d : ℕ} (A B : Set (Domain d)) (s : ℝ) : Set (Domain d) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = (1 - s) • x + s • y}

/-- Log-concavity of a probability, tested on compact sets. Singular laws are allowed. -/
def logConcave {d : ℕ} (μ : Measure (Domain d)) : Prop :=
  ∀ A B : Set (Domain d), IsCompact A → IsCompact B → ∀ s : ℝ, 0 < s → s < 1 →
    (μ.real A) ^ (1 - s) * (μ.real B) ^ s ≤ μ.real (mix A B s)

/-- The two classes of probability laws from Section 1. -/
def admissible (n : ℕ) {d : ℕ} (μ : Measure (Domain d)) : Prop :=
  IsProbabilityMeasure μ ∧
    if n = 0 then logConcave μ
    else d = n ∧ ∃ K : Set (Domain d), IsCompact K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ μ = (volume K)⁻¹ • volume.restrict K

/-- Finite sums of real monomials of total degree at most k with vector coefficients. -/
def polynomial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (P : Domain d → E) : Prop :=
  ∃ (s : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → E),
    (∀ j ∈ s, (∑ i, j i) ≤ k) ∧ ∀ x, P x = ∑ j ∈ s, (∏ i, x i ^ j i) • a j

/-- The positive-order integral mean, including the range below one. -/
def meanNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (Domain d)) (P : Domain d → E) (r : ℝ) : ℝ :=
  (∫ x, ‖P x‖ ^ r ∂μ) ^ (1 / r)

/-- A uniform estimate at the specified dimension class, degree and moment order. -/
def estimate (n k : ℕ) (r C : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop :=
  ∀ (d : ℕ) (μ : Measure (Domain d)), admissible n μ →
    ∀ P : Domain d → E, polynomial k P → 0 < meanNorm μ P r →
      ∀ u : ℝ, 0 < u →
        μ.real {x | ‖P x‖ ≤ u} ≤ C * (u / meanNorm μ P r) ^ (1 / (k : ℝ))

/-- The exponential or rescaled simplex moment in Section 1. -/
def modelMoment (n : ℕ) (h : ℝ) : ℝ :=
  if n = 0 then Real.Gamma (h + 1)
  else (n : ℝ) ^ h * Real.Gamma (h + 1) * Real.Gamma ((n : ℝ) + 1) /
    Real.Gamma ((n : ℝ) + h + 1)

/-- The proposed least coefficient, with the constant-polynomial branch for k = 1. -/
def sharp (n k : ℕ) (r : ℝ) : ℝ :=
  if k = 1 then max 1 (2 * (modelMoment n r) ^ (1 / r))
  else (2 : ℝ) ^ (2 - 1 / (k : ℝ)) * (modelMoment n (k * r)) ^ (1 / (k * r))

open R193.Actual
open scoped Pointwise

/-- The two presentations of Minkowski combinations have the same points. -/
lemma mix_eq {d : ℕ} (A B : Set (Domain d)) (s : ℝ) :
    mix A B s = (1 - s) • A + s • B := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_add.mpr ⟨_, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩,
      _, Set.mem_smul_set.mpr ⟨y, hy, rfl⟩, rfl⟩
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hv
    exact ⟨x, hx, y, hy, rfl⟩

/-- Reindex the finite monomial list by finitely supported multiindices. -/
lemma asVector {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Domain d → E} (h : polynomial k P) :
    ∃ Q : VectorPolynomial d E, vpDegreeLE Q k ∧ P = vpEval Q := by
  classical
  obtain ⟨s, a, hs, hP⟩ := h
  let e : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let S := s.image e
  let f := fun j : Fin d →₀ ℕ => if j ∈ S then a (e.symm j) else 0
  have hf : ∀ j, f j ≠ 0 → j ∈ S := by
    intro j hj
    by_contra hn
    exact hj (if_neg hn)
  let Q := Finsupp.onFinset S f hf
  have hsub : Q.support ⊆ S := Finsupp.support_onFinset_subset
  refine ⟨Q, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsub hj)
    exact hs i hi
  · funext x
    have hsum : (∑ j ∈ Q.support, (∏ i, x i ^ j i) • Q j) =
        ∑ j ∈ S, (∏ i, x i ^ j i) • Q j := by
      apply Finset.sum_subset hsub
      intro j _ hn
      rw [Finsupp.notMem_support_iff.mp hn, smul_zero]
    rw [hP, vpEval, hsum]
    unfold S
    rw [Finset.sum_image e.injective.injOn]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hm : e j ∈ S := Finset.mem_image_of_mem e hj
    have he : Q (e j) = a j := by
      change f (e j) = a j
      rw [show f (e j) = a (e.symm (e j)) from if_pos hm, e.symm_apply_apply]
    rw [he]
    rfl

/-- Finitely supported coefficients yield an ordinary finite monomial list. -/
lemma asList {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : VectorPolynomial d E} (h : vpDegreeLE Q k) : polynomial k (vpEval Q) := by
  classical
  let e : (Fin d →₀ ℕ) ≃ (Fin d → ℕ) := Finsupp.equivFunOnFinite
  refine ⟨Q.support.image e, fun j => Q (e.symm j), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact h i hi
  · intro x
    rw [Finset.sum_image e.injective.injOn]
    unfold vpEval
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∏ j : Fin d, x j ^ i j) • Q i = (∏ j : Fin d, x j ^ e i j) • Q (e.symm (e i))
    rw [e.symm_apply_apply]
    rfl

/-- A positive integral mean rules out the default value of an undefined integral. -/
lemma moment_integrable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {P : Domain d → E} {μ : Measure (Domain d)} {r : ℝ}
    (hr : 0 < r) (h : 0 < meanNorm μ P r) :
    Integrable (fun x => ‖P x‖ ^ r) μ := by
  by_contra hn
  rw [meanNorm, integral_undef hn, Real.zero_rpow (one_div_pos.mpr hr).ne'] at h
  exact lt_irrefl _ h

/-- Conversion of both formula branches, including the affine maximum. -/
lemma sharp_eq (n k : ℕ) (hk : 1 ≤ k) (r : ℝ) :
    sharp n k r = R193.C_kr k r (if n = 0 then R193.expMoment (k * r)
      else R193.simplexMoment n (k * r)) := by
  have hM (h : ℝ) : modelMoment n h =
      if n = 0 then R193.expMoment h else R193.simplexMoment n h := by
    unfold modelMoment R193.expMoment R193.simplexMoment
    rw [add_comm h 1, add_comm (n : ℝ) 1,
      show (n : ℝ) + h + 1 = 1 + n + h by ring]
  by_cases hk1 : k = 1
  · subst k
    simp only [sharp, if_true, R193.C_kr_one, R193.C_affine, Nat.cast_one, one_mul, hM]
  · rw [sharp, if_neg hk1, R193.C_kr_of_ge_two (by omega), R193.C_high, hM]

/-- Theorem 1.1. Scalar and uniform Banach-valued Carbery–Wright constants coincide. -/
theorem theorem_1_1 (n k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) :
    IsLeast {C : ℝ | estimate n k r C ℝ} (sharp n k r) ∧
    IsLeast {C : ℝ | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E], estimate n k r C E} (sharp n k r) := by
  have upper : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E], estimate n k r (sharp n k r) E := by
    intro E _ _ _ d μ hμ P hP hN u hu
    obtain ⟨Q, hQ, rfl⟩ := asVector hP
    have hi := moment_integrable hr hN
    obtain ⟨hprob, hclass⟩ := hμ
    rw [sharp_eq n k hk r]
    by_cases hn : n = 0
    · rw [if_pos hn] at hclass ⊢
      have hlog : LogConcaveMeasure μ := by
        simpa only [logConcave, mix_eq, LogConcaveMeasure] using hclass
      exact (actual_logConcave_Banach_isLeast hk hr).1 d E μ hprob hlog Q hQ u hu hi hN
    · rw [if_neg hn] at hclass ⊢
      obtain ⟨rfl, K, hK, hc, hne, rfl⟩ := hclass
      exact (actual_body_Banach_isLeast (by omega) hk hr).1 E K
        ⟨hK, hc, hne⟩ Q hQ u hu hi hN
  have lower : ∀ C : ℝ, estimate n k r C ℝ → sharp n k r ≤ C := by
    intro C hC
    rw [sharp_eq n k hk r]
    by_cases hn : n = 0
    · rw [if_pos hn]
      apply (actual_logConcave_polynomial_isLeast hk hr).2
      intro d μ hprob hlog Q hQ u hu _ hN
      have ha : admissible n μ := by
        refine ⟨hprob, ?_⟩
        rw [if_pos hn]
        simpa only [logConcave, mix_eq, LogConcaveMeasure] using hlog
      exact hC d μ ha _ (asList hQ) hN u hu
    · rw [if_neg hn]
      apply (actual_fixed_dimension_isLeast_unconditional (n := n) (by omega) hk hr).2
      intro K hK Q hQ u hu _ hN
      have ha : admissible n (normalizedVolume K) := by
        refine ⟨normalizedVolume_probability hK, ?_⟩
        rw [if_neg hn]
        exact ⟨rfl, K, hK.1, hK.2.1, hK.2.2, rfl⟩
      exact hC n _ ha _ (asList hQ) hN u hu
  exact ⟨⟨upper ℝ, fun {C} hC => lower C hC⟩,
    ⟨upper, fun {C} hC => lower C (hC ℝ)⟩⟩

/-- The survival function at a nonnegative argument, extended by one to negative values. -/
def survival (θ w : ℝ) : ℝ :=
  if w < 0 then 1 else if θ = 0 then Real.exp (-w)
  else (max (1 - θ * w) 0) ^ (1 / θ)

/-- The density on the interior of the positive support; endpoint values are immaterial. -/
def density (θ w : ℝ) : ℝ :=
  if 0 < w ∧ θ * w < 1 then
    if θ = 0 then Real.exp (-w) else (1 - θ * w) ^ (1 / θ - 1)
  else 0

/-- The probability measure of W for the full range 0 ≤ θ ≤ 1. -/
def law (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun w => ENNReal.ofReal (density θ w))

/-- The common upper envelope evaluated at a realization of W. -/
def envelope (k : ℕ) (t w : ℝ) : ℝ :=
  if w ≤ t then 1 else (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (2 * w / t - 1)

/-- Interior support, expressed without division at θ = 0. -/
lemma interior_iff {θ t : ℝ} (hθ : 0 ≤ θ) :
    (0 < t ∧ θ * t < 1) ↔ R193.thetaInterior θ t := by
  rcases hθ.eq_or_lt with h | h
  · subst θ
    simp [R193.thetaInterior]
  · simp only [R193.thetaInterior, h.ne', false_or, lt_div_iff₀ h, mul_comm θ t]

/-- The density in the independent statement defines the same law as the model clock. -/
lemma law_eq {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    law θ = R193.modelMeasure θ := by
  rw [law, R193.modelMeasure_eq_density hθ hθ₁, densityLaw,
    ← withDensity_indicator (R193.thetaSupport_measurable θ)]
  congr 1
  funext w
  have hs : w ∈ R193.thetaSupport θ ↔ 0 < w ∧ θ * w < 1 := by
    rw [interior_iff hθ]
    by_cases h : θ = 0 <;>
      simp [R193.thetaSupport, R193.thetaInterior, h]
  by_cases hw : 0 < w ∧ θ * w < 1
  · rw [Set.indicator_of_mem (hs.mpr hw), density, if_pos hw, R193.thetaPdf,
      max_eq_right (sub_nonneg.mpr hw.2.le)]
  · rw [Set.indicator_of_notMem (mt hs.mp hw), density, if_neg hw, ENNReal.ofReal_zero]

/-- Lemma 2.1. Every strict upper tail is bounded by that of the common envelope. -/
theorem lemma_2_1 (n k d : ℕ) (hk : 1 ≤ k) (μ : Measure (Domain d))
    (hμ : admissible n μ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Domain d → E) (hP : polynomial k P)
    (u : ℝ) (hu : 0 < u) (p t : ℝ) (hp : p = μ.real {x | ‖P x‖ ≤ u})
    (hp₀ : 0 < p) (hp₁ : p < 1) (ht : (law (1 / (n : ℝ))).real (Iic t) = p) :
    ∀ b : ℝ, μ.real {x | b < ‖P x‖ / u} ≤
      (law (1 / (n : ℝ))).real {w | b < envelope k t w} := by
  obtain ⟨Q, hQ, rfl⟩ := asVector hP
  have hθ : 0 ≤ 1 / (n : ℝ) := by positivity
  have hθ₁ : 1 / (n : ℝ) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using one_div_le_one_div_of_le zero_lt_one hn'
  rw [law_eq hθ hθ₁] at ht ⊢
  have htpos : 0 < t := by
    by_contra! hn
    rw [measureReal_Iic_of_survival, R193.modelMeasure_survival _ hθ,
      R193.thetaSurv, if_pos hn, sub_self] at ht
    exact hp₀.ne ht
  obtain ⟨hprob, hclass⟩ := hμ
  letI := hprob
  intro b
  by_cases hn : n = 0
  · rw [if_pos hn] at hclass
    rw [hn, Nat.cast_zero, div_zero, R193.modelMeasure_zero_eq] at ht ⊢
    have hlog : LogConcaveMeasure μ := by
      simpa only [logConcave, mix_eq, LogConcaveMeasure] using hclass
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (actual_lemma_2_1_logConcave_at μ hlog Q hk hQ hu htpos
        (hp.symm.trans ht.symm) b)
  · rw [if_neg hn] at hclass
    obtain ⟨hd, K, hK, hc, hne, hvol⟩ := hclass
    subst d
    subst μ
    have hn' : 1 ≤ n := by omega
    letI := simplexLaw_probability hn'
    rw [R193.modelMeasure_inv_nat_eq hn'] at ht ⊢
    have hbody : IsConvexBody K := ⟨hK, hc, hne⟩
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (actual_lemma_2_1_body_at hn' hbody Q hk hQ hu htpos
        (hp.symm.trans ht.symm) b)

/-- The function M in Proposition 4.1. -/
def affineMoment (θ r t : ℝ) : ℝ :=
  ∫ w, ((1 - survival θ t) * (if w ≤ t then 1 else 2 * w / t - 1)) ^ r ∂(law θ)

/-- Proposition 4.1. The supremum over all interior thresholds for each real θ in [0,1]. -/
theorem proposition_4_1 (θ r : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hr : 0 < r) :
    IsLUB (affineMoment θ r '' {t : ℝ | 0 < t ∧ θ * t < 1})
      (max 1 ((2 : ℝ) ^ r * (∫ w, w ^ r ∂(law θ)))) := by
  have hset : {t : ℝ | 0 < t ∧ θ * t < 1} = {t | R193.thetaInterior θ t} :=
    Set.ext (fun _ => interior_iff hθ₀)
  have hfn (t : ℝ) (ht : R193.thetaInterior θ t) :
      affineMoment θ r t = R193.affineModelMoment θ r t := by
    have he : survival θ t = R193.thetaSurv θ t := by
      rw [survival, R193.thetaSurv, if_neg (not_lt.mpr ht.1.le),
        if_neg (not_le.mpr ht.1), max_comm (1 - θ * t) 0]
    rw [affineMoment, he, law_eq hθ₀ hθ₁, R193.modelMeasure_affine_actualMoment hθ₀ ht hr]
  have him : affineMoment θ r '' {t | R193.thetaInterior θ t} =
      R193.affineModelMoment θ r '' {t | R193.thetaInterior θ t} :=
    Set.image_congr (fun t ht => hfn t ht)
  rw [hset, him,
    law_eq hθ₀ hθ₁, ← R193.actual_proposition_4_1 hθ₀ hθ₁ hr]
  apply isLUB_ciSup_set
  · refine ⟨max 1 ((2 : ℝ) ^ r * (∫ w, w ^ r ∂R193.modelMeasure θ)), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact R193.modelMeasure_affine_upper hθ₀ hθ₁ ht hr
  · refine ⟨1 / 2, (interior_iff hθ₀).mp ⟨by norm_num, ?_⟩⟩
    linarith

end PalomarR193
