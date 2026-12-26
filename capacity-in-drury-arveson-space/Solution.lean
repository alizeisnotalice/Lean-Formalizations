module

public import Mathlib
public import R144

/-!
# Capacity in Drury–Arveson Space

Statement comparison for Hexagon 2612.07285v3. The finite Gram inequality
realizes the closed balls of a scalar RKHS directly as sets of functions.
The Gram tests are related to the completed spans by Hahn–Banach and Riesz duality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PTZ.R144

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The open unit ball, with its subspace topology. -/
abbrev Ball (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ < 1}

/-- The paper uses the convention linear in the first variable. -/
def pairing (x z : Ball H) : ℂ := ⟪z.val, x.val⟫_ℂ

/-- Drury–Arveson reproducing kernel. -/
def K (x z : Ball H) : ℂ := (1 - pairing x z)⁻¹

/-- Real part of the denominator. -/
def D (x z : Ball H) : ℝ := 1 - (pairing x z).re

/-- Modulus of the denominator. -/
def delta (x z : Ball H) : ℝ := ‖1 - pairing x z‖

/-- Real part kernel in the denominator notation of the paper. -/
def R (x z : Ball H) : ℝ := D x z / (delta x z) ^ 2

/-- The same real kernel acting on complex coefficients. -/
def RC (x z : Ball H) : ℂ := R x z

/-- Quadratic form on any finite tuple, with repetitions permitted. -/
def gram (k : Ball H → Ball H → ℂ) {n : ℕ} (x : Fin n → Ball H) (c : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * k (x i) (x j) * c j

/-- Positive definiteness in the non-strict sense for complex coefficients. -/
def positiveDefinite (k : Ball H → Ball H → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ball H) (c : Fin n → ℂ),
    (gram k x c).im = 0 ∧ 0 ≤ (gram k x c).re

/-- Closed ball of squared radius b, by duality against the span of kernel sections. -/
def normSqLE (k : Ball H → Ball H → ℂ) (f : Ball H → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (n : ℕ) (x : Fin n → Ball H) (c : Fin n → ℂ),
    ‖∑ i, conj (c i) * f (x i)‖ ^ 2 ≤ b * (gram k x c).re

/-- Membership in the RKHS with exact squared norm b. -/
def normSqIs (k : Ball H → Ball H → ℂ) (f : Ball H → ℂ) (b : ℝ) : Prop :=
  IsLeast {a : ℝ | normSqLE k f a} b

variable [MeasurableSpace H] [BorelSpace H]

/-- Squared evaluation embedding norm, with infinity allowed. -/
def embeddingSq (k : Ball H → Ball H → ℂ) (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ (f : Ball H → ℂ) (_ : normSqLE k f 1), ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ

/-- Borel probability carried by E. -/
def probOn (E : Set (Ball H)) (σ : Measure (Ball H)) : Prop :=
  σ univ = 1 ∧ σ Eᶜ = 0

/-- Potential of a compactly supported finite measure. -/
def potential (muEq : Measure (Ball H)) (x : Ball H) : ℝ :=
  ∫ z, R x z ∂muEq

/-- Energy for the real part kernel. -/
def energy (σ : Measure (Ball H)) : ℝ := ∫ x, potential σ x ∂σ

/-- Energy minimality among probabilities on E. -/
def minimizes (E : Set (Ball H)) (σ : Measure (Ball H)) : Prop :=
  probOn E σ ∧ ∀ τ, probOn E τ → energy σ ≤ energy τ

/-- Reciprocal of the infimal energy on nonempty compact sets and zero on the empty set. -/
def capacity (E : Set (Ball H)) : ℝ := by
  classical
  exact if E.Nonempty then (sInf {a : ℝ | ∃ σ, probOn E σ ∧ energy σ = a})⁻¹ else 0

/-- Optimal compact-set testing constant Bμ. -/
def testing (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ (E : Set (Ball H)) (_ : IsCompact E) (_ : E.Nonempty),
    μ E / ENNReal.ofReal (capacity E)

/-- Complex integration using the bilinear pairing given by complex multiplication. -/
def complexIntegral (ν : VectorMeasure (Ball H) ℂ) (f : Ball H → ℂ) : ℂ :=
  ν.integral f (ContinuousLinearMap.mul ℝ ℂ)

/-- Pointwise realization of the integral of kernel sections. -/
def sectionIntegral (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ)
    (x : Ball H) : ℂ := complexIntegral ν (k x)

/-- The outer integral is against the conjugate measure, via conjugating twice. -/
def complexEnergy (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ) : ℂ :=
  conj (complexIntegral ν (fun x => conj (sectionIntegral k ν x)))

/-- Kernel-integral identity including membership and reality of the complex double integral. -/
def integralIdentity (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ) : Prop :=
  ∃ b : ℝ, normSqIs k (sectionIntegral k ν) b ∧ complexEnergy k ν = (b : ℂ)

/-- Equilibrium measure associated to a minimizing probability. -/
def equilibrium (E : Set (Ball H)) (σ : Measure (Ball H)) : Measure (Ball H) :=
  ENNReal.ofReal (capacity E) • σ

/-- Topological support relative to the open ball. -/
def supportSet (μ : Measure (Ball H)) : Set (Ball H) :=
  {x | ∀ U : Set (Ball H), IsOpen U → x ∈ U → 0 < μ U}

variable [hcomplete : CompleteSpace H] [hsep : TopologicalSpace.SeparableSpace H]
include hcomplete hsep

-- The two ball subtypes differ only by this set comprehension.
attribute [local instance_reducible] _root_.R144.openUnitBall

/-- The real denominator does not change when the kernel convention is reversed. -/
theorem D_eq_source (x z : Ball H) : D x z = _root_.R144.D x.val z.val :=
  _root_.R144.D_symm _ _

/-- Modulus is invariant under the same conjugation. -/
theorem delta_eq_source (x z : Ball H) : delta x z = _root_.R144.Δ x.val z.val :=
  _root_.R144.Δ_symm _ _

/-- Identification of the real-part kernel with the source kernel. -/
theorem R_eq_source (x z : Ball H) : R x z = _root_.R144.R x.val z.val := by
  rw [R, D_eq_source, delta_eq_source, _root_.R144.R_eq_div]

/-- Equality of ambient potentials, for any Borel measure. -/
theorem potential_eq_source (μ : Measure (Ball H)) (x : Ball H) :
    potential μ x = _root_.R144.Actual.ambientPotential μ x := by
  simp only [potential, _root_.R144.Actual.ambientPotential, R_eq_source] <;> rfl

/-- First two assertions of Lemma 2.1, with the imaginary part checked as well. -/
theorem real_kernel_positivity :
    positiveDefinite (RC (H := H)) ∧ (∀ x z : Ball H, 1 / 2 ≤ R x z) := by
  constructor
  · intro n x c
    have h : gram RC x c =
        ((‖∑ i, c i • _root_.R144.Actual.rKernelVector (x i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← _root_.R144.Actual.actual_R_gram_identity x c]
      unfold gram
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [RC, R_eq_source, _root_.R144.Actual.RK]
      ring
    rw [h, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  · intro x z
    rw [R_eq_source]
    exact _root_.R144.half_le_R x.property z.property

/-- Pushforward along the subtype inclusion preserves the double kernel integral. -/
theorem energy_pushforward {E : Set (Ball H)} (hE : IsCompact E) (ν : Measure E) :
    energy (ν.map ((↑) : E → Ball H)) = _root_.R144.Actual.probEnergy E ν := by
  have he := MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet
  unfold energy potential _root_.R144.Actual.probEnergy
  rw [he.integral_map]
  apply integral_congr_ae
  filter_upwards with x
  rw [he.integral_map]
  simp only [R_eq_source] <;> rfl

/-- A probability on the compact subtype gives an ambient probability supported there. -/
theorem probOn_pushforward {E : Set (Ball H)} (hE : IsCompact E) (ν : Measure E)
    [IsProbabilityMeasure ν] : probOn E (ν.map ((↑) : E → Ball H)) := by
  constructor
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]
  · rw [Measure.map_apply measurable_subtype_coe hE.isClosed.measurableSet.compl]
    have hpre : ((↑) : E → Ball H) ⁻¹' Eᶜ = ∅ := by
      ext x
      simp [x.property]
    rw [hpre, measure_empty]

/-- Compactly carried ambient probabilities have an exact subtype realization. -/
theorem probOn_representation {E : Set (Ball H)} (hE : IsCompact E)
    {σ : Measure (Ball H)} (hσ : probOn E σ) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν.map ((↑) : E → Ball H) = σ := by
  let ν := σ.comap ((↑) : E → Ball H)
  have hm : ν.map ((↑) : E → Ball H) = σ :=
    _root_.R144.Actual.charge_subtype_map hE σ hσ.2
  refine ⟨ν, ⟨?_⟩, hm⟩
  have h := congrArg (fun μ : Measure (Ball H) => μ univ) hm
  change (ν.map ((↑) : E → Ball H)) univ = σ univ at h
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, hσ.1] at h
  exact h

/-- The two realizations of probability capacity agree on every compact set. -/
theorem capacity_eq_source {E : Set (Ball H)} (hE : IsCompact E) :
    capacity E = _root_.R144.Actual.probabilityCapacity E := by
  classical
  have hs : {a : ℝ | ∃ σ, probOn E σ ∧ energy σ = a} =
      _root_.R144.Actual.energySet E := by
    ext a
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨ν, hν, rfl⟩ := probOn_representation hE hσ
      exact ⟨ν, hν, energy_pushforward hE ν⟩
    · rintro ⟨ν, hν, rfl⟩
      letI := hν
      exact ⟨_, probOn_pushforward hE ν, energy_pushforward hE ν⟩
  unfold capacity _root_.R144.Actual.probabilityCapacity
  rw [hs] <;> rfl

/-- Identification of the extended compact testing constants. -/
theorem testing_eq_source (μ : Measure (Ball H)) :
    testing μ = _root_.R144.Actual.capacityConstant μ := by
  unfold testing _root_.R144.Actual.capacityConstant
  apply le_antisymm
  · refine iSup_le fun E => iSup_le fun hE => iSup_le fun hne => ?_
    rw [capacity_eq_source hE]
    exact le_iSup (fun S : {S : Set (Ball H) // IsCompact S ∧ S.Nonempty} =>
      μ S.val / ENNReal.ofReal (_root_.R144.Actual.probabilityCapacity S.val)) ⟨E,hE,hne⟩
  · refine iSup_le fun E => ?_
    rw [← capacity_eq_source E.property.1]
    exact le_iSup_of_le E.val (le_iSup_of_le E.property.1 (le_iSup_of_le E.property.2 le_rfl))

/-- Attainment clause of Lemma 2.2 in the ambient formulation. -/
theorem capacity_attained (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ σ, minimizes E σ ∧ capacity E = (energy σ)⁻¹ := by
  obtain ⟨ν, hν, hm, hc⟩ := _root_.R144.Actual.actual_probability_minimum hE hne
  letI := hν
  refine ⟨_, ⟨probOn_pushforward hE ν, ?_⟩, ?_⟩
  · intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := probOn_representation hE hτ
    rw [energy_pushforward hE, energy_pushforward hE]
    exact hm.2 ⟨ρ, hρ, rfl⟩
  · rw [capacity_eq_source hE, energy_pushforward hE, hc]

/-- Lemma 3.1. Both denominator comparisons on the open ball. -/
theorem lemma_3_1 (a b c : Ball H) :
    D a c ≤ 2 * (D a b + D b c) ∧ delta a c ≤ 3 * (delta a b + delta b c) := by
  simp only [D_eq_source, delta_eq_source]
  exact _root_.R144.Actual.actual_geometry_lemma a b c

/-- Lemma 3.2. The box is defined by a strict inequality, with arbitrary positive scale. -/
theorem lemma_3_2 (muEq : Measure (Ball H)) [IsFiniteMeasure muEq]
    (F : Set (Ball H)) (hF : IsCompact F) (hsupp : muEq Fᶜ = 0)
    (hU : ∀ x ∈ F, potential muEq x ≤ 1) (x : Ball H) (s : ℝ) (hs : 0 < s) :
    muEq {z | delta x z < s} ≤ ENNReal.ofReal (81 * s) := by
  have hu : ∀ z ∈ F, _root_.R144.Actual.ambientPotential muEq z ≤ 1 := by
    simpa only [potential_eq_source] using hU
  have h := _root_.R144.Actual.actual_measure_box hF muEq hsupp hu x hs
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_measureReal (measure_ne_top _ _)] at h'
  simp only [delta_eq_source]
  exact h'

/-- Proposition 3.3. The weak maximum principle also applies to an empty support. -/
theorem proposition_3_3 (muEq : Measure (Ball H)) [IsFiniteMeasure muEq]
    (F : Set (Ball H)) (hF : IsCompact F) (hsupp : muEq Fᶜ = 0)
    (hU : ∀ x ∈ F, potential muEq x ≤ 1) :
    ∀ x : Ball H, potential muEq x ≤ 1440 := by
  have hu : ∀ z ∈ F, _root_.R144.Actual.ambientPotential muEq z ≤ 1 := by
    simpa only [potential_eq_source] using hU
  intro x
  rw [potential_eq_source]
  exact _root_.R144.Actual.actual_measure_maximum hF muEq hsupp hu x

/-- The two numerical capacity bounds in Lemma 2.2. -/
theorem capacity_bounds (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    0 < capacity E ∧ capacity E ≤ 2 := by
  rw [capacity_eq_source hE]
  exact _root_.R144.Actual.probabilityCapacity_le_two hE hne

/-- Energy approximation in Lemma 2.2, including the ambient support condition. -/
theorem finite_approximation (E : Set (Ball H)) (hE : IsCompact E)
    (σ : Measure (Ball H)) (hσ : probOn E σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ, probOn E τ ∧ (∃ S : Set (Ball H), S.Finite ∧ S ⊆ E ∧ τ Sᶜ = 0) ∧
      |energy τ - energy σ| < ε := by
  classical
  obtain ⟨ν, hν, rfl⟩ := probOn_representation hE hσ
  letI := hν
  obtain ⟨S, hs, w, _, _, hp, he⟩ :=
    _root_.R144.Actual.actual_atomic_probability_energy_approx hE ν hε
  letI := hp
  refine ⟨_, probOn_pushforward hE (_root_.R144.Actual.atomicLaw S hs w),
    ⟨S, S.finite_toSet, hs, ?_⟩, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe S.finite_toSet.measurableSet.compl,
      _root_.R144.Actual.atomicLaw, sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.smul_apply, Measure.dirac_apply,
      Set.indicator_of_notMem, smul_zero]
    exact fun h => h i.property
  · rw [energy_pushforward hE, energy_pushforward hE]
    exact he

section Representation

set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {k : Ball H → Ball H → ℂ} {v : Ball H → V}

/-- In the first-variable convention the test coefficients on vectors are conjugated. -/
theorem gram_formula (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    {n : ℕ} (x : Fin n → Ball H) (c : Fin n → ℂ) :
    gram k x c = ((‖∑ i, conj (c i) • v (x i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, conj (c i) • v (x i)))
  unfold gram
  rw [Finset.sum_comm]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hk,
    starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cauchy–Schwarz gives the Gram test on each Hilbert ball. -/
theorem gram_test (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    (g : V) {b : ℝ} (hg : ‖g‖ ^ 2 ≤ b) :
    normSqLE k (fun x => ⟪g, v x⟫_ℂ) b := by
  refine ⟨(sq_nonneg _).trans hg, ?_⟩
  intro n x c
  rw [gram_formula hk, Complex.ofReal_re]
  let y := ∑ i, conj (c i) • v (x i)
  have h : ∑ i, conj (c i) * ⟪g, v (x i)⟫_ℂ = ⟪g, y⟫_ℂ := by
    simp only [y, inner_sum, inner_smul_right]
  rw [h]
  calc
    _ ≤ (‖g‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ ≤ b * ‖y‖ ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)

/-- Enumerate the support to use a test indexed by a finite ordinal. -/
theorem sum_enumeration {W : Type*} [AddCommGroup W] [Module ℂ W]
    (t : Ball H → W) (a : Ball H →₀ ℂ) {n : ℕ} (e : Fin n ≃ ↥a.support) :
    Finsupp.linearCombination ℂ t a = ∑ i, a (e i).val • t (e i).val := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_attach a.support]
  exact (e.sum_comp (fun j : ↥a.support => a j.val • t j.val)).symm

variable [CompleteSpace V]

/-- The finite Gram tests bound a functional on the span. Extend it isometrically
and take its Riesz representative in the ambient Hilbert space. -/
theorem gram_representative (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    {f : Ball H → ℂ} {b : ℝ} (hf : normSqLE k f b) :
    ∃ g : V, ‖g‖ ^ 2 ≤ b ∧ ∀ x, f x = ⟪g, v x⟫_ℂ := by
  classical
  let A := Finsupp.linearCombination ℂ v
  let L := Finsupp.linearCombination ℂ f
  have bound (a : Ball H →₀ ℂ) : ‖L a‖ ≤ Real.sqrt b * ‖A a‖ := by
    let e := (Fintype.equivFin ↥a.support).symm
    have h := hf.2 _ (fun i => (e i).val) (fun i => conj (a (e i).val))
    rw [gram_formula hk, Complex.ofReal_re] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hf.1]
    simpa only [L, A, sum_enumeration f a e, sum_enumeration v a e,
      smul_eq_mul, starRingEnd_self_apply] using h
  let P := A.rangeRestrict
  have hp : Function.Surjective P := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  have hker : LinearMap.ker P ≤ LinearMap.ker L := by
    intro a ha
    have hz : A a = 0 := congrArg Subtype.val (show P a = 0 from LinearMap.mem_ker.mp ha)
    apply LinearMap.mem_ker.mpr
    exact norm_le_zero_iff.mp (by simpa [hz] using bound a)
  let r := (P.liftOfSurjective hp) ⟨L, hker⟩
  have hr (a : Ball H →₀ ℂ) : r (P a) = L a :=
    LinearMap.equivOfSurjective_apply hp hker
  have hrb (x : LinearMap.range A) : ‖r x‖ ≤ Real.sqrt b * ‖x‖ := by
    obtain ⟨a, rfl⟩ := hp x
    rw [hr]
    exact bound a
  let φ := r.mkContinuous (Real.sqrt b) hrb
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range A) φ
  refine ⟨(InnerProductSpace.toDual ℂ V).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact (pow_le_pow_left₀ (norm_nonneg _) (φ.opNorm_le_bound (Real.sqrt_nonneg _) hrb) 2).trans
      (Real.sq_sqrt hf.1).le
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    have he : g (A (Finsupp.single x 1)) = L (Finsupp.single x 1) :=
      (hg (P (Finsupp.single x 1))).trans (hr _)
    simpa only [A, L, Finsupp.linearCombination_single, one_smul] using he.symm

/-- Injectivity of evaluation makes the norm of the representative exact. -/
theorem gram_exact (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    (hi : Function.Injective (fun g : V => fun x => ⟪v x, g⟫_ℂ)) (g : V) :
    normSqIs k (fun x => ⟪g, v x⟫_ℂ) (‖g‖ ^ 2) := by
  refine ⟨gram_test hk g le_rfl, ?_⟩
  intro b hb
  obtain ⟨u, hu, he⟩ := gram_representative hk (f := fun x => ⟪g, v x⟫_ℂ) (b := b) hb
  have hgu : g = u := by
    apply hi
    funext x
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (he x)
  exact hgu.symm ▸ hu

/-- Normalization of a nonzero vector changes the unnormalized squared integral
by the reciprocal squared norm. The argument allows an infinite integral. -/
theorem embedding_formula (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    (μ : Measure (Ball H)) :
    embeddingSq k μ = ⨆ g : V, (∫⁻ x, ENNReal.ofReal (‖⟪v x, g⟫_ℂ‖ ^ 2) ∂μ) /
      ENNReal.ofReal (‖g‖ ^ 2) := by
  unfold embeddingSq
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun hf => ?_
    obtain ⟨g, hg, he⟩ := gram_representative hk hf
    refine le_iSup_of_le g ?_
    simp_rw [he, norm_inner_symm (𝕜 := ℂ) g]
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right (bot_le : (0 : ℝ≥0∞) ≤ _) (ENNReal.one_le_inv.mpr
      ((ENNReal.ofReal_le_ofReal hg).trans_eq ENNReal.ofReal_one))
  · refine iSup_le fun g => ?_
    by_cases hg : g = 0
    · simp [hg]
    have hn := norm_pos_iff.mpr hg
    let u : V := ((‖g‖⁻¹ : ℝ) : ℂ) • g
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    refine le_iSup_of_le (fun x => ⟪u, v x⟫_ℂ)
      (le_iSup_of_le (gram_test hk u (by simp [hu] : ‖u‖ ^ 2 ≤ 1)) ?_)
    have hd : (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hn 2)).ne'
    rw [div_eq_mul_inv, mul_comm, ← lintegral_const_mul' _ _ hd]
    apply lintegral_mono
    intro x
    dsimp only [u]
    rw [inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), mul_pow, inv_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (pow_pos hn 2), norm_inner_symm (𝕜 := ℂ) g]

/-- The source realizes the complex kernel with the inner product in reversed order. -/
theorem complex_vectors (x y : Ball H) :
    K x y = ⟪_root_.R144.Actual.kernelVector y, _root_.R144.Actual.kernelVector x⟫_ℂ :=
  (_root_.R144.Actual.kernelVector_inner y x).symm

/-- The real kernel is unchanged by the reversal. -/
theorem real_vectors (x y : Ball H) :
    RC x y = ⟪_root_.R144.Actual.rKernelVector y, _root_.R144.Actual.rKernelVector x⟫_ℂ := by
  rw [_root_.R144.Actual.rKernelVector_inner, _root_.R144.Actual.RK, RC, R_eq_source,
    _root_.R144.R_symm x.val y.val]

/-- The Drury–Arveson embedding agrees with its completed span realization. -/
theorem embedding_K (μ : Measure (Ball H)) :
    embeddingSq K μ = _root_.R144.Actual.embeddingNormSq μ :=
  embedding_formula complex_vectors μ

/-- The real-part embedding agrees with its completed span realization. -/
theorem embedding_R (μ : Measure (Ball H)) :
    embeddingSq RC μ = _root_.R144.Actual.rEmbeddingNormSq μ :=
  embedding_formula real_vectors μ

end Representation

/-- Theorem 1.1. Dimension-independent two-sided estimate including unbounded embeddings. -/
theorem theorem_1_1 (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    testing μ ≤ embeddingSq K μ ∧ embeddingSq K μ ≤ 17286 * testing μ := by
  rw [testing_eq_source, embedding_K]
  exact _root_.R144.Actual.actual_R144_main μ

/-- Lemma 2.1. Positivity and the comparison of the two complex RKHS embeddings. -/
theorem lemma_2_1 (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    positiveDefinite (RC (H := H)) ∧
    (∀ x z : Ball H, 1 / 2 ≤ R x z) ∧
    embeddingSq RC μ ≤ embeddingSq K μ ∧ embeddingSq K μ ≤ 2 * embeddingSq RC μ := by
  rw [embedding_R, embedding_K]
  exact ⟨(real_kernel_positivity (H := H)).1, (real_kernel_positivity (H := H)).2,
    (_root_.R144.Actual.actual_lemma_2_1 μ).2.2⟩

/-- Proposition 5.1. The dyadic family is any finite subset of the integers. -/
theorem proposition_5_1 (f : Ball H → ℂ) (b : ℝ) (hf : normSqIs RC f b)
    (J : Finset ℤ) (F : ℤ → Set (Ball H)) (hF : ∀ j ∈ J, IsCompact (F j))
    (hlevel : ∀ j ∈ J, ∀ x ∈ F j, (2 : ℝ) ^ j ≤ ‖f x‖) :
    (∑ j ∈ J, (4 : ℝ) ^ j * capacity (F j)) ≤ 2881 * b := by
  obtain ⟨g, hg, he⟩ := gram_representative real_vectors (f := f) (b := b) hf.1
  have h := _root_.R144.Actual.actual_r_strong_capacity J g F hF (by
    intro j hj x hx
    have hx' := hlevel j hj x hx
    rw [he x, norm_inner_symm (𝕜 := ℂ) g] at hx'
    exact hx')
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
  apply Finset.sum_le_sum
  intro j hj
  rw [capacity_eq_source (hF j hj)]

/-- Lemma 4.1. All five conclusions for any minimizing probability. -/
theorem lemma_4_1 (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty)
    (σ : Measure (Ball H)) (hσ : minimizes E σ) :
    let muEq := equilibrium E σ
    let U := potential muEq
    muEq E = ENNReal.ofReal (capacity E) ∧
    normSqIs RC (fun x => (U x : ℂ)) (capacity E) ∧
    (∀ x ∈ E, 1 ≤ U x) ∧ (∀ x ∈ supportSet muEq, U x = 1) ∧
    (∀ x, U x ≤ 1440) := by
  dsimp only
  obtain ⟨ν, hν, rfl⟩ := probOn_representation hE hσ.1
  letI := hν
  have hmin : IsLeast (_root_.R144.Actual.energySet E)
      (_root_.R144.Actual.probEnergy E ν) := by
    refine ⟨⟨ν, hν, rfl⟩, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    letI := hρ
    simpa only [energy_pushforward hE] using hσ.2 _ (probOn_pushforward hE ρ)
  let lam := _root_.R144.Actual.equilibriumCharge ν
  letI : IsFiniteMeasure lam := Measure.smul_finite ν ENNReal.ofReal_ne_top
  have hm : equilibrium E (ν.map ((↑) : E → Ball H)) =
      _root_.R144.Actual.equilibriumAmbient ν := by
    rw [equilibrium, capacity_eq_source hE, _root_.R144.Actual.equilibriumAmbient,
      _root_.R144.Actual.equilibriumCharge, Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    rfl
  have hp : potential (_root_.R144.Actual.equilibriumAmbient ν) =
      _root_.R144.Actual.chargePotential lam := by
    funext x
    rw [potential_eq_source]
    exact _root_.R144.Actual.chargePotential_map hE lam x
  obtain ⟨_, hn, hl, hs, hu⟩ := _root_.R144.Actual.actual_equilibrium_measure hE hne ν hmin
  constructor
  · have hpre : ((↑) : E → Ball H) ⁻¹' E = univ := by
      ext x
      simp [x.property]
    rw [equilibrium, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_subtype_coe hE.isClosed.measurableSet, hpre, measure_univ,
      mul_one]
  rw [hm, hp, capacity_eq_source hE]
  refine ⟨?_, hl, ?_, hu⟩
  · let g := _root_.R144.Actual.rChargeVector lam
    have he : (fun x : Ball H => (_root_.R144.Actual.chargePotential lam x : ℂ)) =
        (fun x => ⟪g, _root_.R144.Actual.rKernelVector x⟫_ℂ) := by
      funext x
      have hx : ⟪_root_.R144.Actual.rKernelVector x, g⟫_ℂ =
          (_root_.R144.Actual.chargePotential lam x : ℂ) :=
        _root_.R144.Actual.rChargeEval hE lam x
      rw [← inner_conj_symm (𝕜 := ℂ) g, hx, Complex.conj_ofReal]
    rw [he, ← hn]
    exact gram_exact real_vectors _root_.R144.Actual.rKernelEval_injective g
  · intro x hx
    exact hs x (fun U hU hxu => (hx U hU hxu).ne')

/-- Multiplication in the complex pairing commutes with complex scaling of the integrand. -/
theorem integral_smul_complex (ν : VectorMeasure (Ball H) ℂ)
    (c : ℂ) (f : Ball H → ℂ) :
    complexIntegral ν (fun x => c * f x) = c * complexIntegral ν f := by
  change complexIntegral ν (c • f) = c • complexIntegral ν f
  simp only [complexIntegral, VectorMeasure.integral_eq_setToFun]
  refine setToFun_smul _ ?_ c f
  intro d s z
  rw [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply, cbmApplyMeasure_apply]
  change (d * z) * ν s = d * (z * ν s)
  exact mul_assoc _ _ _

/-- For a continuous feature map, integration against the complex measure defines a
bounded complex functional on the feature space. Its Riesz representative gives
both pointwise kernel integration and the conjugated outer integral. -/
theorem integral_identity_of_features
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {k : Ball H → Ball H → ℂ} {v : Ball H → V}
    (hk : ∀ x y, k x y = ⟪v y, v x⟫_ℂ)
    (hi : Function.Injective (fun g : V => fun x => ⟪v x, g⟫_ℂ))
    (hv : Continuous v) {E : Set (Ball H)} (hE : IsCompact E)
    (ν : VectorMeasure (Ball H) ℂ) (hfin : ν.variation univ < ⊤)
    (hs : ν.variation Eᶜ = 0) : integralIdentity k ν := by
  letI : IsFiniteMeasure ν.variation := ⟨hfin⟩
  have hae : ∀ᵐ x ∂ν.variation, x ∈ E := ae_iff.mpr hs
  have hint (g : V) : ν.Integrable (fun x => ⟪v x, g⟫_ℂ) := by
    have h : IntegrableOn (fun x => ⟪v x, g⟫_ℂ) E ν.variation :=
      (hv.inner continuous_const).continuousOn.integrableOn_compact hE
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun g => complexIntegral ν (fun x => ⟪v x, g⟫_ℂ)
    map_add' := by
      intro g u
      simp only [inner_add_right, complexIntegral]
      exact VectorMeasure.integral_fun_add (hint g) (hint u)
    map_smul' := by
      intro c g
      simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
      exact integral_smul_complex ν c (fun x => ⟪v x, g⟫_ℂ) }
  obtain ⟨M, hM⟩ := hE.exists_bound_of_continuousOn hv.continuousOn
  let B := ContinuousLinearMap.mul ℝ ℂ
  have bound (g : V) : ‖L g‖ ≤ M * ‖B‖ * ν.variation.real univ * ‖g‖ := by
    have h : ∀ᵐ x ∂ν.variation, ‖⟪v x, g⟫_ℂ‖ ≤ M * ‖g‖ := by
      filter_upwards [hae] with x hx
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg g))
    calc
      ‖L g‖ ≤ M * ‖g‖ * ‖B‖ * ν.variation.real univ :=
        VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν) (B := B)
          (f := fun x => ⟪v x, g⟫_ℂ) h
      _ = _ := by ring
  let φ := L.mkContinuous _ bound
  let u := (InnerProductSpace.toDual ℂ V).symm φ
  have hu (g : V) : ⟪u, g⟫_ℂ = complexIntegral ν (fun x => ⟪v x, g⟫_ℂ) :=
    InnerProductSpace.toDual_symm_apply
  have he : sectionIntegral k ν = fun x => ⟪u, v x⟫_ℂ := by
    funext x
    rw [hu, sectionIntegral, show k x = (fun y => ⟪v y, v x⟫_ℂ) from funext (hk x)]
  refine ⟨‖u‖ ^ 2, ?_, ?_⟩
  · rw [he]
    exact gram_exact hk hi u
  · unfold complexEnergy
    simp only [he, inner_conj_symm]
    rw [← hu u, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, map_pow]
    exact congrArg (fun z : ℂ => z ^ 2) (Complex.conj_ofReal ‖u‖)

/-- Lemma 2.2. Minimum, bounds, finite approximation and both integral formulas. -/
theorem lemma_2_2 (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    (∃ σ, minimizes E σ ∧ capacity E = (energy σ)⁻¹) ∧
    0 < capacity E ∧ capacity E ≤ 2 ∧
    (∀ σ, probOn E σ → ∀ ε : ℝ, 0 < ε →
      ∃ τ, probOn E τ ∧ (∃ S : Set (Ball H), S.Finite ∧ S ⊆ E ∧ τ Sᶜ = 0) ∧
        |energy τ - energy σ| < ε) ∧
    (∀ ν : VectorMeasure (Ball H) ℂ, ν.variation univ < ⊤ → ν.variation Eᶜ = 0 →
      integralIdentity RC ν ∧ integralIdentity K ν) := by
  obtain ⟨hp, hu⟩ := capacity_bounds E hE hne
  refine ⟨capacity_attained E hE hne, hp, hu, finite_approximation E hE, ?_⟩
  intro ν hfin hs
  exact ⟨integral_identity_of_features real_vectors _root_.R144.Actual.rKernelEval_injective
      _root_.R144.Actual.rKernelVector_continuous hE ν hfin hs,
    integral_identity_of_features complex_vectors _root_.R144.Actual.druryEval_injective
      _root_.R144.Actual.kernelVector_continuous hE ν hfin hs⟩

end PTZ.R144
