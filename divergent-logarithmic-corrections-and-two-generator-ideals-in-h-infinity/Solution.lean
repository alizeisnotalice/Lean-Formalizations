module

public import Mathlib
public import R427

/-!
# Divergent logarithmic corrections and two-generator ideals in H-infinity

Comparison proof scripts for Hexagon 2612.07746v1.
The scalar disk, radial rows and independent output blocks have separate targets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate

open R427 (unitDisk mem_unitDisk_iff MonotoneWeight Phi Phi_zero Phi_of_pos
  paperTheorem1_1_proved rowNorm rowNorm_nonneg Lval monomial polyP1 polyP2 normA1 normA2
  normP1 normP2 weightB tauN polyQ selectedEven expQ sigmaNR actual_pairNormF pairNormF
  actual_variable_target_gate paper_radial_all_larger_powers paper_radial_power_sharpness
  IsRadialNorm rowNorm_ge_first rowNorm_ge_second
  TwoHilbert hpair twoMonomialRow twoMonomialRow_apply twoMonomialRow_norm
  radialSharpF1 radialSharpF2 radialSharpRow_sq columnOp columnOp_apply columnOp_adjoint
  columnOp_diffOn columnOp_norm_le blockRowOperator blockRowOperator_apply
  matrixSharpDelta matrixSharpDelta_pos matrixSharpDelta_le_one matrixSharpDegree
  matrixSharpRows matrixSharpVector matrixSharpColumn matrixSharpColumn_diff
  matrixSharpLowerConst matrixSharp_lower_const_pos actual_matrix_sharp_data
  paper_matrix_sharpness_lower separatedDegree_ge_two paper_matrix_upper
  paper_common_profiles_arbitrary DiagonalOrder SharpDomain
  CircleOne circlePoint vectorCircleTrace vectorCircleL2Map vector_circle_norm_sq ActualH2
  infTauVector infTauVector_norm infTauVector_diff infTauBound infF infTau
  infDelta infDelta_pos infN infN_ge_two infL_pos infL infMass infWeight peakMass
  infTau_matrix_order paper_infinite_output_obstruction InfDomain InfOutput)

namespace PTZ.R427

/-- The open complex unit disc. -/
def disc : Set ℂ := {z | ‖z‖ < 1}

/-- A bounded analytic function on the disc, using the norm of its actual codomain. -/
def boundedAnalytic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : ℂ → V) : Prop :=
  DifferentiableOn ℂ f disc ∧ ∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B

/-- Bounded nonnegative nonincreasing profiles, with only their nonnegative arguments used. -/
def profile (ψ : ℝ → ℝ) : Prop :=
  AntitoneOn ψ (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t) ∧
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ψ t ≤ M

/-- The divergent integral in Treil's conjecture. -/
def divergent (ψ : ℝ → ℝ) : Prop :=
  (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (ψ t) ∂volume) = ⊤

/-- The scalar majorant Φ with the specified value at zero. -/
def phi (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else s ^ 2 * ψ (Real.log ((s ^ 2)⁻¹))

/-- Pointwise Euclidean norm of a two-generator row. -/
def pairNorm (F₁ F₂ : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.sqrt (‖F₁ z‖ ^ 2 + ‖F₂ z‖ ^ 2)

/-- Fixed spacing L of the finite alternating templates. -/
def L : ℕ := 100

/-- Frequencies of the template, ending with the constant monomial. -/
def frequency (N R i : ℕ) : ℕ := if i < N then L * R ^ (N - 1 - i) else 0

/-- Positive coefficient of the i-th monomial. -/
def coeff (i : ℕ) : ℝ := Real.exp (-((L : ℝ) * i) / 2)

/-- Individual term of the unnormalized finite pair. -/
def term (N R i : ℕ) (z : ℂ) : ℂ := (coeff i : ℂ) * z ^ frequency N R i

/-- Even (parity zero) and odd (parity one) polynomials including index N. -/
def polynomial (N R parity : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1), if i % 2 = parity then term N R i z else 0

/-- Component of the normalized template pair. -/
def generator (N R parity : ℕ) (z : ℂ) : ℂ :=
  polynomial N R parity z / polynomial N R parity 1 / (Real.sqrt 2 : ℂ)

/-- Sample bᵢ of the logarithmic correction, also used at i = N for b*. -/
def sample (ψ : ℝ → ℝ) (i : ℕ) : ℝ := ψ (((i : ℝ) + 3) * L)

/-- Error parameter σ_N. The subtraction in its exponent takes place in the reals. -/
def sigma (N R : ℕ) : ℝ := N * Real.exp (((N : ℝ) - R + 1) * L / 2)

/-- Frequency separation required by equation (2.2). -/
def separated (ψ : ℝ → ℝ) (N R : ℕ) : Prop :=
  sigma N R ≤ (1 / 1000000 : ℝ) * Real.exp (-(L : ℝ) / 2) * sample ψ N / (1 + ψ 0)

/-- Variable target, written in monomials to implement the polynomial value at zero. -/
def target (ψ : ℝ → ℝ) (N R : ℕ) (z : ℂ) : ℂ :=
  (1 / 10000 : ℂ) * ∑ i ∈ Finset.range N,
    if 2 ≤ i ∧ i % 2 = 0 then
      ((sample ψ i * coeff i * coeff (i + 1) : ℝ) : ℂ) *
        z ^ (frequency N R i + frequency N R (i + 1) - 1)
    else 0

/-- A contractive analytic row whose operator norm depends only on the radius. -/
def radialRow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : ℂ → E →L[ℂ] ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ (∀ z ∈ disc, ‖F z‖ ≤ 1) ∧
    ∀ z ∈ disc, ∀ w ∈ disc, ‖z‖ = ‖w‖ → ‖F z‖ = ‖F w‖

/-- A uniform bound C for the power q over all radial rows on a given Hilbert space. -/
def radialEstimate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q C : ℝ) : Prop :=
  ∀ (F : ℂ → E →L[ℂ] ℂ) (τ : ℂ → ℂ), radialRow F → DifferentiableOn ℂ τ disc →
    (∀ z ∈ disc, ‖τ z‖ ≤ ‖F z‖ ^ q) →
    ∃ G : ℂ → E, DifferentiableOn ℂ G disc ∧ ∀ z ∈ disc, F z (G z) = τ z ∧ ‖G z‖ ≤ C

/-- Two-dimensional Hilbert space for the monomial examples. -/
abbrev Pair := EuclideanSpace ℂ (Fin 2)

/-- The Hilbert output with orthogonal scalar coordinates indexed by I. -/
abbrev Output (I : Type*) := lp (fun _ : I => ℂ) 2

/-- The input for a sum of two-monomial blocks. -/
abbrev Pairs (I : Type*) := lp (fun _ : I => Pair) 2

/-- Row hypotheses for the independent-block theorem, including the radial power series. -/
def independentRows {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ) : Prop :=
  ∀ i, radialRow (F i) ∧ ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ Summable w ∧
    (∑' j, w j) ≤ 1 ∧ ∀ z ∈ disc, ‖F i z‖ ^ 2 = ∑' j, w j * ‖z‖ ^ (2 * j)

/-- The full quadratic-form order for TT* against a nonnegative diagonal.
Testing also in the domain variable recovers the squared norm of T* v. -/
def matrixOrder {I : Type*} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (T : U →L[ℂ] Output I) (D : I → ℝ) : Prop :=
  ∀ (u : U) (v : Output I),
    ‖⟪v, T u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ∑' i, D i * ‖v i‖ ^ 2

/-- The rank-one case of the full order, for a target column. -/
def columnOrder {I : Type*} (τ : Output I) (D : I → ℝ) : Prop :=
  ∀ v : Output I, ‖⟪v, τ⟫_ℂ‖ ^ 2 ≤ ∑' i, D i * ‖v i‖ ^ 2

/-- Independent-row factorization estimate with the actual Hilbert direct sum as codomain. -/
def blockEstimate {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ) (p B : ℝ)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] : Prop :=
  ∀ τ : ℂ → U →L[ℂ] Output I, DifferentiableOn ℂ τ disc →
    (∀ z ∈ disc, matrixOrder (τ z) (fun i => (‖F i z‖ ^ 2 : ℝ) ^ p)) →
    ∃ G : ℂ → U →L[ℂ] lp E 2, DifferentiableOn ℂ G disc ∧
      ∀ z ∈ disc, ‖G z‖ ≤ B ∧ ∀ (u : U) (i : I), F i z (G z u i) = τ z u i

/-- Growth of the optimal constant in the number of independent outputs. -/
def growth (p : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (1 / (2 * (p - 1)))

/-- Normalized two-monomial row applied to one Hilbert block. -/
def mono (δ : ℝ) (N : ℕ) (z : ℂ) (v : Pair) : ℂ :=
  ((δ : ℂ) * v 0 + z ^ N * v 1) / (Real.sqrt (1 + δ ^ 2) : ℂ)

/-- Squared row norm, the corresponding diagonal entry of FF*. -/
def diagonal (δ : ℝ) (N : ℕ) (z : ℂ) : ℝ :=
  (δ ^ 2 + ‖z‖ ^ (2 * N)) / (1 + δ ^ 2)

/-- Sharp lower estimate with scalar domain and two monomials in each output row. -/
def sharpBlocks (p c : ℝ) (m : ℕ) : Prop :=
  ∃ (δ : ℝ) (N : Fin m → ℕ) (τ : ℂ → Output (Fin m)),
    0 < δ ∧ δ ≤ 1 ∧ (∀ i, 2 ≤ N i) ∧ boundedAnalytic τ ∧
    (∀ z ∈ disc, columnOrder (τ z) (fun i => diagonal δ (N i) z ^ p)) ∧
    ∀ (G : ℂ → Pairs (Fin m)) (B : ℝ), DifferentiableOn ℂ G disc →
      (∀ z ∈ disc, ∀ i, mono δ (N i) z (G z i) = τ z i) →
      (∀ z ∈ disc, ‖G z‖ ≤ B) → c * growth p m ≤ B

/-- The analytic H² condition on a column, with normalized angular Lebesgue measure. -/
def inHardyTwo (G : ℂ → Pairs ℕ) : Prop :=
  DifferentiableOn ℂ G disc ∧
    (⨆ (r : ℝ) (_ : 0 < r) (_ : r < 1),
      ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖G ((r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        ∂volume) < ⊤

/-- The diagonal functional calculus for the infinite-output inequality. -/
def correctedSquare (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x * ψ (Real.log x⁻¹)) ^ 2

/-- The two presentations of the open disc agree. -/
theorem disc_eq_source : disc = unitDisk := by
  ext z
  exact (mem_unitDisk_iff z).symm

/-- Monotonicity supplies the canonical upper bound given by the value at zero. -/
def asWeight (ψ : ℝ → ℝ) (h : profile ψ) : MonotoneWeight where
  toFun := ψ
  nonneg := h.2.1
  antitone := by
    intro s t hs hst
    exact h.1 hs (hs.trans hst) hst
  bounded := fun _ ht => h.1 le_rfl ht ht

/-- Agreement of the two majorants at all nonnegative arguments. -/
theorem phi_eq_source (ψ : ℝ → ℝ) (h : profile ψ) {s : ℝ} (hs : 0 ≤ s) :
    phi ψ s = Phi (asWeight ψ h) s := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    simp [phi, Phi_zero]
  · rw [phi, if_neg hp.ne', Phi_of_pos _ hp] <;> rfl

/-- First numbered result. -/
theorem theorem_1_1 (ψ : ℝ → ℝ) (hψ : profile ψ) (hdiv : divergent ψ) :
    ∃ F₁ F₂ τ : ℂ → ℂ, boundedAnalytic F₁ ∧ boundedAnalytic F₂ ∧ boundedAnalytic τ ∧
      (∀ z ∈ disc, pairNorm F₁ F₂ z ≤ 1 ∧ ‖τ z‖ ≤ phi ψ (pairNorm F₁ F₂ z) ∧
        (F₁ z ≠ 0 ∨ F₂ z ≠ 0)) ∧
      ¬ ∃ g₁ g₂ : ℂ → ℂ, boundedAnalytic g₁ ∧ boundedAnalytic g₂ ∧
        ∀ z ∈ disc, F₁ z * g₁ z + F₂ z * g₂ z = τ z := by
  have hd : _root_.R427.MonotoneWeight.HasActualDivergentIntegral (asWeight ψ hψ) := by
    unfold _root_.R427.MonotoneWeight.HasActualDivergentIntegral
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hdiv
  obtain ⟨F₁,F₂,τ,h₁,h₂,hτ,hbound,hgate,hzero,hno⟩ := paperTheorem1_1_proved _ hd
  unfold boundedAnalytic
  rw [disc_eq_source]
  refine ⟨F₁,F₂,τ,h₁,h₂,hτ,?_,hno⟩
  intro z hz
  refine ⟨hbound z hz,?_,hzero z hz⟩
  change ‖τ z‖ ≤ phi ψ (rowNorm F₁ F₂ z)
  rw [phi_eq_source ψ hψ (rowNorm_nonneg F₁ F₂ z)]
  exact hgate z hz

/-- Agreement of the coefficients of the alternating polynomial. -/
theorem coeff_eq_source (i : ℕ) : PTZ.R427.coeff i = _root_.R427.coeff i := by
  unfold PTZ.R427.coeff _root_.R427.coeff
  congr 1
  norm_num [L, Lval] <;> ring

/-- Agreement of all monomials, including the terminal constant. -/
theorem term_eq_source (N R i : ℕ) (z : ℂ) : term N R i z = monomial N R i z := by
  rw [term, coeff_eq_source] <;> rfl

/-- Identification of the two polynomial normalizations. -/
theorem generators_eq_source (N R : ℕ) :
    generator N R 0 = (fun w => normP1 N R w / (Real.sqrt 2 : ℂ)) ∧
    generator N R 1 = (fun w => normP2 N R w / (Real.sqrt 2 : ℂ)) := by
  have h0 : ∀ z, polynomial N R 0 z = polyP1 N R z := by
    intro z
    simp only [polynomial, polyP1, Finset.sum_filter, Nat.even_iff, term_eq_source]
  have h1 : ∀ z, polynomial N R 1 z = polyP2 N R z := by
    intro z
    simp only [polynomial, polyP2, Finset.sum_filter, Nat.odd_iff, term_eq_source]
  have hA : polyP1 N R 1 = (normA1 N : ℂ) := by
    simp only [polyP1, monomial, one_pow, mul_one, normA1, Complex.ofReal_sum]
  have hB : polyP2 N R 1 = (normA2 N : ℂ) := by
    simp only [polyP2, monomial, one_pow, mul_one, normA2, Complex.ofReal_sum]
  constructor
  · funext z
    rw [generator, h0, h0, hA, normP1]
  · funext z
    rw [generator, h1, h1, hB, normP2]

/-- Identification of the selected terms and the exact scaling of the variable target. -/
theorem target_eq_source (ψ : ℝ → ℝ) (hψ : profile ψ) (N R : ℕ) (z : ℂ) :
    target ψ N R z = tauN (asWeight ψ hψ) N R z := by
  have hb (i : ℕ) : sample ψ i = weightB (asWeight ψ hψ) i := by
    change ψ (((i : ℝ) + 3) * (L : ℝ)) = ψ (((i : ℝ) + 3) * Lval)
    norm_num [L,Lval]
  have hs : (1/10000 : ℂ) = (1e-4 : ℂ) := by norm_num
  simp only [target, tauN, polyQ, selectedEven, Finset.sum_filter, Nat.even_iff, hs, hb,
    coeff_eq_source, expQ]
  <;> rfl

/-- Second numbered result. -/
theorem lemma_3_1 (ψ : ℝ → ℝ) (hψ : profile ψ) (N R : ℕ)
    (hodd : Odd N) (hN : 3 ≤ N) (hR : 100 ≤ R) (hsep : separated ψ N R) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖target ψ N R z‖ ≤ (1 / 4 : ℝ) *
        phi ψ (pairNorm (generator N R 0) (generator N R 1) z / 2) := by
  have hs : sigmaNR N R ≤ (1e-6:ℝ) * (asWeight ψ hψ (((N:ℝ)+3)*Lval) /
      (1 + asWeight ψ hψ 0)) * Real.exp (-Lval / 2) := by
    unfold separated sigma sample at hsep
    change sigmaNR N R ≤ (1e-6:ℝ) * (ψ (((N:ℝ)+3)*Lval) /
      (1 + ψ 0)) * Real.exp (-Lval / 2)
    norm_num [L, sigmaNR, Lval] at hsep ⊢
    convert hsep using 1 <;> ring
  intro z hz
  obtain ⟨h0,h1⟩ := generators_eq_source N R
  rw [target_eq_source ψ hψ, h0, h1]
  change ‖tauN (asWeight ψ hψ) N R z‖ ≤ (1 / 4 : ℝ) * phi ψ
    (rowNorm (fun w => normP1 N R w / (Real.sqrt 2 : ℂ))
      (fun w => normP2 N R w / (Real.sqrt 2 : ℂ)) z / 2)
  rw [actual_pairNormF]
  have hp : 0 ≤ pairNormF N R z / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  rw [phi_eq_source ψ hψ hp]
  exact actual_variable_target_gate _ hN hR hs hz

/-- Two scalar generators bundled into a bounded complex linear functional. -/
def pairRow (f g : ℂ → ℂ) (z : ℂ) : Pair →L[ℂ] ℂ :=
  f z • EuclideanSpace.proj 0 + g z • EuclideanSpace.proj 1

/-- Identification of the operator norm with the Euclidean row norm. -/
theorem pairRow_norm (f g : ℂ → ℂ) (z : ℂ) :
    ‖pairRow f g z‖ = rowNorm f g z := by
  let v : Pair := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![conj (f z), conj (g z)]
  have hv : pairRow f g z = innerSL ℂ v := by
    ext w
    change f z * w 0 + g z * w 1 = ⟪v, w⟫_ℂ
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change _ = ⟪conj (f z), w 0⟫_ℂ + ⟪conj (g z), w 1⟫_ℂ
    simp [RCLike.inner_apply, mul_comm]
  rw [hv, innerSL_apply_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖conj (f z)‖ ^ 2 + ‖conj (g z)‖ ^ 2) = _
  rw [Complex.norm_conj, Complex.norm_conj, rowNorm]

/-- Third numbered result. -/
theorem theorem_6_1 :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E], ∀ q : ℝ, 2 ≤ q → radialEstimate E q 20) ∧
    (∀ q : ℝ, 0 < q → q < 2 → ∀ C : ℝ, 0 < C → ¬ radialEstimate Pair q C) := by
  constructor
  · intro E _ _ _ _ q hq
    unfold radialEstimate radialRow
    rw [disc_eq_source]
    intro F τ hF ht hg
    obtain ⟨G,hG,hb,he⟩ := paper_radial_all_larger_powers hF.1 hF.2.2 hF.2.1 ht hq hg
    exact ⟨G,hG,fun z hz => ⟨he z hz, (hb z hz).trans (by norm_num)⟩⟩
  · intro q hq hq2 C _ he
    obtain ⟨f,g,τ,hf,hg,hτ,hb,hr,hgate,hno⟩ := paper_radial_power_sharpness q hq hq2 C
    unfold radialEstimate radialRow at he
    rw [disc_eq_source] at he
    have hd : DifferentiableOn ℂ (pairRow f g) unitDisk := by
      unfold pairRow
      exact (hf.1.smul (differentiableOn_const _)).add (hg.1.smul (differentiableOn_const _))
    have hbound : ∀ z ∈ unitDisk, ‖pairRow f g z‖ ≤ 1 := by
      simpa only [pairRow_norm] using hb
    have hrad : IsRadialNorm (pairRow f g) := by
      intro z _ w _ h
      rw [pairRow_norm, pairRow_norm]
      exact hr z w h
    obtain ⟨G,hG,hsol⟩ := he (pairRow f g) τ ⟨hd,hbound,hrad⟩ hτ.1
      (by simpa only [pairRow_norm] using hgate)
    let u := fun z => G z 0
    let v := fun z => G z 1
    have hn (z : ℂ) : rowNorm u v z = ‖G z‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> rfl
    have hB (z : ℂ) (hz : z ∈ unitDisk) : rowNorm u v z ≤ C := by
      rw [hn]
      exact (hsol z hz).2
    apply hno
    refine ⟨u,v,⟨?_,C,fun z hz => (rowNorm_ge_first u v z).trans (hB z hz)⟩,
      ⟨?_,C,fun z hz => (rowNorm_ge_second u v z).trans (hB z hz)⟩,
      fun z hz => (hsol z hz).1,hB⟩
    · exact (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.comp_differentiableOn hG
    · exact (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.comp_differentiableOn hG

section Transport

set_option maxHeartbeats 1800000

variable {I : Type*} {X : I → Type*} {Y : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]

/-- The square norm identity for a Hilbert sum also works for arbitrary index sets. -/
theorem sum_norm_sq (x : lp X 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

/-- The defining square sum converges. -/
theorem square_summable (x : lp X 2) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)

/-- Pointwise action of a family of contractions on a square-summable family. -/
def onBlocks (T : ∀ i, X i →L[ℂ] Y i) (h : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (x : lp X 2) : lp Y 2 := by
  refine ⟨fun i => T i (x i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  have hs : Summable (fun i => ‖T i (x i)‖ ^ 2) :=
    (square_summable x).of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i _) 2)
  simpa using hs

/-- Pointwise evaluation for the direct sum. -/
theorem onBlocks_apply (T : ∀ i, X i →L[ℂ] Y i) (h : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (x : lp X 2) (i : I) : onBlocks T h x i = T i (x i) := rfl

/-- A direct sum of contractions is a contraction. -/
theorem onBlocks_norm (T : ∀ i, X i →L[ℂ] Y i) (h : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (x : lp X 2) : ‖onBlocks T h x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sum_norm_sq, sum_norm_sq]
  exact (square_summable (onBlocks T h x)).tsum_le_tsum
    (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i _) 2) (square_summable x)

/-- The genuine bounded block map on the direct sum. -/
def blockMap (T : ∀ i, X i →L[ℂ] Y i) (h : ∀ i x, ‖T i x‖ ≤ ‖x‖) :
    lp X 2 →L[ℂ] lp Y 2 :=
  (show lp X 2 →ₗ[ℂ] lp Y 2 from
    { toFun := onBlocks T h
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        simp [onBlocks_apply, lp.coeFn_add]
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        simp [onBlocks_apply, lp.coeFn_smul] }).mkContinuous 1
    (fun x => by
      change ‖onBlocks T h x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact onBlocks_norm T h x)

/-- Coordinate formula for the bounded block map. -/
theorem blockMap_apply (T : ∀ i, X i →L[ℂ] Y i) (h : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (x : lp X 2) (i : I) : blockMap T h x i = T i (x i) := by
  change onBlocks T h x i = T i (x i)
  exact onBlocks_apply T h x i

/-- Two-dimensional Euclidean vectors as the source's Hilbert product. -/
def packPair : Pair →L[ℂ] TwoHilbert :=
  (show Pair →ₗ[ℂ] TwoHilbert from
    { toFun := fun v => hpair (v 0) (v 1)
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }).mkContinuous 1 (by
        intro v
        rw [one_mul]
        change ‖hpair (v 0) (v 1)‖ ≤ ‖v‖
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> exact le_rfl)

/-- Pair packing preserves each norm. -/
theorem packPair_norm (v : Pair) : ‖packPair v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> rfl

/-- The same packing works for finite or infinite output families. -/
def packAll (I : Type*) : Pairs I →L[ℂ] lp (fun _ : I => TwoHilbert) 2 :=
  blockMap (fun _ : I => packPair) (fun _ v => (packPair_norm v).le)

theorem packAll_apply (v : Pairs I) (i : I) : packAll I v i = packPair (v i) := by
  unfold packAll
  rw [blockMap_apply]

/-- Norm equality in the full direct sum. -/
theorem packAll_norm (v : Pairs I) : ‖packAll I v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sum_norm_sq, sum_norm_sq]
  apply tsum_congr
  intro i
  rw [packAll_apply, packPair_norm]

/-- The actual coordinate row after identifying the Hilbert products. -/
theorem packed_monomial (δ : ℝ) (N : ℕ) (z : ℂ) (v : Pair) :
    twoMonomialRow δ N z (packPair v) = mono δ N z v := by
  rw [twoMonomialRow_apply, radialSharpF1, radialSharpF2, mono]
  change (δ : ℂ) / _ * v 0 + z ^ N / _ * v 1 = _
  ring

/-- Testing on the adjoint vector recovers the quadratic form bound. -/
theorem adjoint_bound {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (T : U →L[ℂ] V) (v : V) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u, ‖⟪v, T u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * B) : ‖T.adjoint v‖ ^ 2 ≤ B := by
  by_cases hz : T.adjoint v = 0
  · simpa [hz] using hb
  have hv := h (T.adjoint v)
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hv
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
  simpa only [sq (‖T.adjoint v‖ ^ 2)] using hv

end Transport

section FiniteOutputs

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

/-- Uniform upper estimate on arbitrary finite Hilbert blocks, transported by the
coordinate-preserving isometry between finite lp and PiLp. -/
theorem finite_upper (p : ℝ) (hp : 2 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (E : Fin m → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ)
    (hF : independentRows F) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] :
    blockEstimate F p (Real.sqrt (1 + 289 * 3 ^ (p - 2)) * growth p m) U := by
  unfold independentRows radialRow at hF
  unfold blockEstimate
  rw [disc_eq_source] at hF ⊢
  intro τ hd horder
  let e := lpPiLpₗᵢ (p := 2) (fun _ : Fin m => ℂ) ℂ
  let j := (lpPiLpₗᵢ (p := 2) E ℂ).symm
  let T := fun z => e.toContinuousLinearEquiv.toContinuousLinearMap.comp (τ z)
  have hT : DifferentiableOn ℂ T unitDisk := by
    exact (differentiableOn_const _).clm_comp hd
  have hD : DiagonalOrder T (fun i z => ‖F i z‖ ^ 2) p := by
    intro z hz v
    apply adjoint_bound _ _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _))
    intro u
    have hv := horder z hz u (e.symm v)
    rw [tsum_fintype] at hv
    have hi := e.inner_map_map (e.symm v) (τ z u)
    rw [e.apply_symm_apply] at hi
    change ‖⟪v, e (τ z u)⟫_ℂ‖ ^ 2 ≤ _
    rw [hi]
    exact hv
  obtain ⟨G,hG,hb,he⟩ := paper_matrix_upper hp hm F (fun i => (hF i).1.1)
    (fun i => (hF i).1.2.2) (fun i => (hF i).1.2.1) T hT hD
  refine ⟨fun z => j.toContinuousLinearEquiv.toContinuousLinearMap.comp (G z),
    (differentiableOn_const _).clm_comp hG, ?_⟩
  intro z hz
  constructor
  · have H : ‖G z‖ ≤ Real.sqrt (1 + 289 * 3 ^ (p - 2)) * growth p m := by
      unfold growth
      exact hb z hz
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (G z)).trans H)
    intro u
    change ‖j (G z u)‖ ≤ _
    rw [j.norm_map]
    exact (G z).le_of_opNorm_le (hb z hz) u
  · intro u i
    have hx := DFunLike.congr_fun (he z hz) u
    exact congrArg (fun v : EuclideanSpace ℂ (Fin m) => v i) hx

/-- Two-monomial witnesses and a uniform lower bound for every solution. -/
theorem finite_lower (p : ℝ) (hp : 2 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    sharpBlocks p (matrixSharpLowerConst p) m := by
  let e := lpPiLpₗᵢ (p := 2) (fun _ : Fin m => ℂ) ℂ
  let j := lpPiLpₗᵢ (p := 2) (fun _ : Fin m => TwoHilbert) ℂ
  let τ := fun z => e.symm (matrixSharpVector p m z)
  obtain ⟨_,_,_,_,horder⟩ := actual_matrix_sharp_data hp hm
  have hd : Differentiable ℂ (matrixSharpVector p m) := by
    have h : Differentiable ℂ (fun z => matrixSharpColumn p m z 1) :=
      (matrixSharpColumn_diff p m).clm_apply (differentiable_const _)
    simpa only [matrixSharpColumn, columnOp_apply, one_smul] using h
  have ht : Differentiable ℂ τ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp hd
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ht.continuous.continuousOn
  refine ⟨matrixSharpDelta p m, fun i => matrixSharpDegree p m i, τ,
    matrixSharpDelta_pos _ _, matrixSharpDelta_le_one hp hm, fun i => separatedDegree_ge_two _ _,
    ⟨ht.differentiableOn, B, fun z hz => hB z (by simpa [Metric.mem_closedBall,
      dist_zero_right] using (show ‖z‖ < 1 from hz).le)⟩, ?_, ?_⟩
  · intro z hz v
    rw [disc_eq_source] at hz
    have H := horder z hz (e v)
    rw [matrixSharpColumn, columnOp_adjoint, norm_inner_symm] at H
    simp only [matrixSharpRows, twoMonomialRow_norm, radialSharpRow_sq] at H
    have hinner := e.inner_map_map v (τ z)
    change ⟪e v, e (e.symm (matrixSharpVector p m z))⟫_ℂ = _ at hinner
    rw [e.apply_symm_apply] at hinner
    rw [← hinner, tsum_fintype]
    exact H
  · intro G M hG he hb
    rw [disc_eq_source] at hG he hb
    letI : IsBoundedSMul ℂ (PiLp 2 (fun _ : Fin m => TwoHilbert)) :=
      IsBoundedSMul.of_norm_smul_le (fun c x => norm_smul_le c x)
    letI : ContinuousSMul ℂ (PiLp 2 (fun _ : Fin m => TwoHilbert)) :=
      IsBoundedSMul.continuousSMul
    let g := fun z => j (packAll (Fin m) (G z))
    have hg : DifferentiableOn ℂ g unitDisk :=
      j.toLinearIsometry.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((packAll (Fin m)).differentiable.comp_differentiableOn hG)
    apply paper_matrix_sharpness_lower hp hm (columnOp_diffOn hg)
    · intro z hz
      apply ContinuousLinearMap.ext
      intro c
      rw [ContinuousLinearMap.comp_apply, columnOp_apply, matrixSharpColumn, columnOp_apply,
        map_smul]
      have hval : blockRowOperator (matrixSharpRows p m) z (g z) =
          matrixSharpVector p m z := by
        ext i
        rw [blockRowOperator_apply, matrixSharpRows]
        have hgj : (g z) i = packPair (G z i) := by
          have hj := congrFun
            (coe_lpPiLpₗᵢ (𝕜 := ℂ) (packAll (Fin m) (G z))) i
          exact hj.trans (packAll_apply (G z) i)
        rw [hgj]
        exact (packed_monomial _ _ _ (G z i)).trans (he z hz i)
      rw [hval]
    · intro z hz
      refine (columnOp_norm_le _).trans ?_
      change ‖j (packAll (Fin m) (G z))‖ ≤ M
      rw [j.norm_map, packAll_norm]
      exact hb z hz

end FiniteOutputs

section CommonProfile

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

/-- Common-profile bound, including the degenerate empty output space. -/
theorem common_upper (p : ℝ) (hp : 2 ≤ p) (I : Type*) (E : I → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ)
    (hF : independentRows F)
    (hc : ∀ i j, ∀ z ∈ disc, ‖F i z‖ ^ 2 = ‖F j z‖ ^ 2)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] :
    blockEstimate F p 20 U := by
  classical
  unfold independentRows radialRow at hF
  unfold blockEstimate
  rw [disc_eq_source] at hF hc ⊢
  intro τ hτ ho
  cases isEmpty_or_nonempty I with
  | inl hi =>
    letI := hi
    refine ⟨fun _ => 0, differentiableOn_const _, ?_⟩
    intro z hz
    refine ⟨?_, fun u i => isEmptyElim i⟩
    change ‖(0 : U →L[ℂ] lp E 2)‖ ≤ 20
    rw [ContinuousLinearMap.opNorm_zero]
    norm_num
  | inr hi =>
    letI := hi
    have hn (z : ℂ) (hz : z ∈ unitDisk) (i : I) (x : E i) : ‖F i z x‖ ≤ ‖x‖ := by
      simpa only [one_mul] using (F i z).le_of_opNorm_le ((hF i).1.2.1 z hz) x
    let A : ℂ → lp E 2 →L[ℂ] Output I := fun z =>
      if hz : z ∈ unitDisk then blockMap (fun i => F i z) (hn z hz) else 0
    have hA : ∀ z ∈ unitDisk, ∀ x i, A z x i = F i z (x i) := by
      intro z hz x i
      rw [show A z = blockMap (fun i => F i z) (hn z hz) from dif_pos hz, blockMap_apply]
    have hcommon : ∀ i j, ∀ z ∈ unitDisk, ‖F i z‖ = ‖F j z‖ :=
      fun i j z hz => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hc i j z hz)
    have hord : ∀ z ∈ unitDisk, ∀ v : Output I,
        ‖(τ z).adjoint v‖ ^ 2 ≤ ∑' i, (‖F i z‖ ^ 2 : ℝ) ^ p * ‖v i‖ ^ 2 := by
      intro z hz v
      exact adjoint_bound _ _ (tsum_nonneg fun _ =>
        mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _))
        (fun u => ho z hz u v)
    obtain ⟨G,hG,hb,he⟩ := paper_common_profiles_arbitrary A F hA
      (fun i => (hF i).1.1) (fun i => (hF i).1.2.2) (fun i => (hF i).1.2.1)
      hcommon τ hτ hp hord
    refine ⟨G,hG,?_⟩
    intro z hz
    refine ⟨(hb z hz).trans (by norm_num), ?_⟩
    intro u i
    rw [← hA z hz]
    exact congrArg (fun v : Output I => v i) (DFunLike.congr_fun (he z hz) u)

/-- Theorem 7.1. Upper bound, sharp two-monomial lower bound and common profiles. -/
theorem theorem_7_1 (p : ℝ) (hp : 2 ≤ p) :
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ (E : Fin m → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
        [∀ i, CompleteSpace (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ),
        independentRows F →
        ∀ (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U],
          blockEstimate F p (C * growth p m) U) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → sharpBlocks p c m) ∧
    (∀ (I : Type*) (E : I → Type*) [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
      (F : ∀ i, ℂ → E i →L[ℂ] ℂ), independentRows F →
      (∀ i j, ∀ z ∈ disc, ‖F i z‖ ^ 2 = ‖F j z‖ ^ 2) →
      ∀ (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U],
        blockEstimate F p 20 U) := by
  refine ⟨⟨Real.sqrt (1 + 289 * 3 ^ (p - 2)), by positivity, ?_⟩,
    ⟨matrixSharpLowerConst p,matrixSharp_lower_const_pos p,finite_lower p hp⟩,?_⟩
  · intro m hm E _ _ _ F hF U _ _ _
    exact finite_upper p hp m hm E F hF U
  · intro I E _ _ _ F hF hc U _ _ _
    exact common_upper p hp I E F hF hc U

end CommonProfile

section InfiniteOutputs

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Angular parametrization in turns agrees with the source's first Fourier character. -/
theorem circlePoint_eq (r t : ℝ) :
    circlePoint r (t : CircleOne) =
      (r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  change (r : ℂ) * AddCircle.fourier 1 (t : CircleOne) = _
  rw [AddCircle.fourier_coe_apply]
  push_cast <;> congr 2 <;> ring

/-- Squared circle norm of the packed column as the radial integral in the challenge. -/
theorem circle_norm_transfer (G : ℂ → Pairs ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hd : DifferentiableOn ℂ (fun z => packAll ℕ (G z)) unitDisk) :
    ‖vectorCircleL2Map (vectorCircleTrace _ hr hr' hd)‖ ^ 2 =
      (∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖G ((r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        ∂volume).toReal := by
  let f := vectorCircleTrace (fun z => packAll ℕ (G z)) hr hr' hd
  have hm : (volume : Measure CircleOne) = @AddCircle.haarAddCircle 1 _ := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [vector_circle_norm_sq]
  change (∫ x, ‖f x‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 _)) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (fun x => sq_nonneg ‖f x‖)) ((f.continuous.norm.pow 2).aestronglyMeasurable),
    ← hm, ← AddCircle.lintegral_preimage 1 0, zero_add,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro t
  change ENNReal.ofReal (‖packAll ℕ (G (circlePoint r (t : CircleOne)))‖ ^ 2) = _
  rw [packAll_norm, circlePoint_eq]

/-- The positive-radius supremum bounds all source radial energies, including at zero. -/
theorem packed_Hardy (G : ℂ → Pairs ℕ) (hG : inHardyTwo G) :
    ActualH2 (fun z => packAll ℕ (G z)) := by
  obtain ⟨hd,hfin⟩ := hG
  rw [disc_eq_source] at hd
  have h : DifferentiableOn ℂ (fun z => packAll ℕ (G z)) unitDisk :=
    (packAll ℕ).differentiable.comp_differentiableOn hd
  let A : ℝ → ℝ≥0∞ := fun r =>
    ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal
      (‖G ((r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ^ 2)
      ∂volume
  let B := ⨆ (r : ℝ) (_ : 0 < r) (_ : r < 1), A r
  have hb : B < ⊤ := hfin
  refine ⟨h,max (A 0).toReal B.toReal,?_⟩
  intro r hr hr'
  rw [circle_norm_transfer G hr hr' h]
  change (A r).toReal ≤ _
  rcases hr.eq_or_lt with he | hp
  · subst r
    exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    apply ENNReal.toReal_mono hb.ne
    exact le_iSup_of_le r (le_iSup_of_le hp (le_iSup_of_le hr' le_rfl))

/-- Proposition 7.2. A diagonal counterexample with no analytic H² solution. -/
theorem proposition_7_2 (ψ : ℝ → ℝ) (hψ : profile ψ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ψ t) :
    ∃ (δ : ℕ → ℝ) (N : ℕ → ℕ) (F : ℂ → Pairs ℕ →L[ℂ] Output ℕ) (τ : ℂ → Output ℕ),
      (∀ i, 0 < δ i ∧ δ i < 1 ∧ 2 ≤ N i) ∧ boundedAnalytic F ∧ boundedAnalytic τ ∧
      (∀ z ∈ disc, ‖F z‖ ≤ 1 ∧ ∀ (v : Pairs ℕ) (i : ℕ),
        F z v i = mono (δ i) (N i) z (v i)) ∧
      (∀ z ∈ disc, columnOrder (τ z)
        (fun i => correctedSquare ψ (diagonal (δ i) (N i) z))) ∧
      ¬ ∃ G : ℂ → Pairs ℕ, inHardyTwo G ∧ ∀ z ∈ disc, F z (G z) = τ z := by
  let w := asWeight ψ hψ
  have hw : ∀ t : ℝ, 0 ≤ t → 0 < w t := hpos
  let F := fun z => (infF w hw z).comp (packAll ℕ)
  let τ := infTauVector w hw
  obtain ⟨hi,hd,hb,hrow,_,_,_,_,_,hno⟩ := paper_infinite_output_obstruction w hw
  have hF : DifferentiableOn ℂ F unitDisk :=
    hd.clm_comp (differentiableOn_const _)
  have hbound (z : ℂ) (hz : z ∈ unitDisk) : ‖F z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have hle := (infF w hw z).le_of_opNorm_le (hb z hz) (packAll ℕ x)
    rw [one_mul,packAll_norm] at hle
    exact hle
  unfold boundedAnalytic
  rw [disc_eq_source]
  refine ⟨infDelta w hw, infN w hw, F, τ, ?_, ⟨hF,1,hbound⟩,
    ⟨infTauVector_diff w hw,infTauBound w hw,fun _ hz => infTauVector_norm w hw hz⟩,
    ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hi i).1,?_,(hi i).2⟩
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (infL_pos w hw i))
  · intro z hz
    refine ⟨hbound z hz,?_⟩
    intro v i
    change infF w hw z (packAll ℕ v) i = _
    rw [hrow z hz, packAll_apply]
    exact packed_monomial _ _ _ (v i)
  · intro z hz v
    have H := infTau_matrix_order w hw hz v
    rw [infTau,columnOp_adjoint,norm_inner_symm] at H
    simp only [infWeight,infMass,peakMass,one_div] at H
    exact H
  · rintro ⟨G,hG,he⟩
    apply hno
    refine ⟨_,packed_Hardy G hG,?_⟩
    intro z hz
    rw [infTau,columnOp_apply,one_smul]
    exact he z hz

end InfiniteOutputs

end PTZ.R427
