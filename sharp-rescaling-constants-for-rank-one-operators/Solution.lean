module

public import Mathlib
public import R369.ActualPaper


/-! # Sharp Rescaling Constants for Rank-One Operators

Comparison targets for Hexagon 2612.07580v1. In the paper's convention the first
argument of a pairing is linear, so ⟨x,ψ⟩ in the paper is inner 𝕜 ψ x in Lean. -/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Classical

namespace PalomarR369

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable {ι : Type*}

/-- Upper Bessel bound as a squared analysis norm, allowing infinity. -/
def bessel (𝕜 : Type) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f : ι → H) : ℝ≥0∞ :=
  ⨆ x : H, ⨆ (_ : ‖x‖ = 1), ∑' i, ENNReal.ofReal (‖inner 𝕜 (f i) x‖ ^ 2)

/-- The unconditional norm C evaluated on pairs of unit vectors. -/
def unconditional (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) : ℝ≥0∞ :=
  ⨆ x : E, ⨆ (_ : ‖x‖ = 1), ⨆ y : F, ⨆ (_ : ‖y‖ = 1),
    ∑' i, ENNReal.ofReal (‖m i‖ * ‖inner 𝕜 (ψ i) x‖ * ‖inner 𝕜 (φ i) y‖)

/-- Infimum B over factorizations, including all indices with vanishing vectors or symbols. -/
def balance (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) : ℝ≥0∞ :=
  ⨅ α : ι → 𝕜, ⨅ β : ι → 𝕜, ⨅ (_ : ∀ i, α i * conj (β i) = m i),
    max (bessel 𝕜 (fun i => α i • φ i)) (bessel 𝕜 (fun i => β i • ψ i))

/-- Mean absolute first coordinate of a uniform unit vector, by the radial formulas in §3. -/
def sphereMean (𝕜 : Type) [RCLike 𝕜] (d : ℕ) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then
    Real.sqrt (2 / Real.pi) / (Real.sqrt 2 *
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))
  else (Real.sqrt Real.pi / 2) / (Real.Gamma ((d : ℝ) + 1 / 2) / Real.Gamma d)

/-- The proposed finite-dimensional constant. -/
def fixedConstant (𝕜 : Type) [RCLike 𝕜] (p q : ℕ) : ℝ :=
  1 / (Real.sqrt ((p : ℝ) * q) * sphereMean 𝕜 p * sphereMean 𝕜 q)

/-- The proposed dimension-independent constant, distinguished by the scalar field. -/
def universalConstant (𝕜 : Type) [RCLike 𝕜] : ℝ :=
  if (RCLike.I : 𝕜) = 0 then Real.pi / 2 else 4 / Real.pi

/-- No dimension restriction for none, or the specified positive finite dimensions for some. -/
def dimensions (𝕜 : Type) [RCLike 𝕜] (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (dims : Option (ℕ × ℕ)) : Prop :=
  match dims with
  | none => True
  | some (p,q) => FiniteDimensional 𝕜 E ∧ FiniteDimensional 𝕜 F ∧
      Module.finrank 𝕜 E = p ∧ Module.finrank 𝕜 F = q

/-- Uniform rescaling inequality on the indicated class of Hilbert spaces and families. -/
def bound (𝕜 : Type) [RCLike 𝕜] (dims : Option (ℕ × ℕ))
    (indexClass : Type → Prop) (K : ℝ) : Prop :=
  ∀ (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂],
    dimensions 𝕜 H₁ H₂ dims →
    ∀ (I : Type), indexClass I → ∀ (m : I → 𝕜) (ψ : I → H₁) (φ : I → H₂),
      unconditional m ψ φ < ⊤ →
      balance m ψ φ ≤ ENNReal.ofReal K * unconditional m ψ φ

/-- The same least constant for all countable families and for finite tests alone. -/
def optimal (𝕜 : Type) [RCLike 𝕜] (dims : Option (ℕ × ℕ)) (K : ℝ) : Prop :=
  IsLeast {L : ℝ | 0 ≤ L ∧ bound 𝕜 dims Countable L} K ∧
  IsLeast {L : ℝ | 0 ≤ L ∧ bound 𝕜 dims Finite L} K

/-- Convex hull of the squared coordinate tests on the unit sphere. -/
def tests (𝕜 : Type) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f : ι → H) : Set (ι → ℝ) :=
  convexHull ℝ {u | ∃ x : H, ‖x‖ = 1 ∧ ∀ i, u i = ‖inner 𝕜 (f i) x‖ ^ 2}

open R369.Actual Metric

set_option maxHeartbeats 2000000

/-- Unit vectors and closed-ball tests give the same finite squared analysis bound. -/
lemma bessel_finite [Fintype ι] (f : ι → E) :
    bessel 𝕜 f = ENNReal.ofReal (besselBound (𝕜 := 𝕜) f) := by
  have hsum (x : E) :
      (∑' i, ENNReal.ofReal (‖inner 𝕜 (f i) x‖ ^ 2)) =
        ENNReal.ofReal (besselSum (𝕜 := 𝕜) f x) := by
    simp only [tsum_fintype, besselSum, momentVector]
    exact (ENNReal.ofReal_sum_of_nonneg (f := fun i => ‖inner 𝕜 (f i) x‖ ^ 2)
      (s := Finset.univ) (fun _ _ => sq_nonneg _)).symm
  have hu : bessel 𝕜 f ≤ ENNReal.ofReal (besselBound (𝕜 := 𝕜) f) := by
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal (besselSum_le_bound (𝕜 := 𝕜) f hx.le)
  refine le_antisymm hu ?_
  have hfin := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  apply besselBound_le
  intro x hx
  by_cases h : x = 0
  · simpa [h, besselSum, momentVector] using (ENNReal.toReal_nonneg (a := bessel 𝕜 f))
  let y := (‖x‖ : 𝕜)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hxy : (‖x‖ : 𝕜) • y = x := by
    unfold y
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h), one_smul]
  have hb : besselSum (𝕜 := 𝕜) f y ≤ (bessel 𝕜 f).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← hsum]
    exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  apply le_trans _ hb
  conv_lhs => rw [← hxy]
  unfold besselSum momentVector
  simp_rw [inner_smul_right, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), mul_pow, ← Finset.mul_sum]
  exact mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (pow_le_one₀ (norm_nonneg _) hx)

/-- The two finite balancing infima agree, including zero terms and trivial spaces. -/
lemma balance_finite [Fintype ι] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) :
    balance m ψ φ = ENNReal.ofReal (rescalingCost m ψ φ) := by
  have hb (α β : ι → 𝕜) (h : ∀ i, α i * star (β i) = m i) :
      balance m ψ φ ≤ ENNReal.ofReal (max
        (besselBound (𝕜 := 𝕜) (fun i => α i • φ i))
        (besselBound (𝕜 := 𝕜) (fun i => β i • ψ i))) := by
    rw [ENNReal.ofReal_max, ← bessel_finite, ← bessel_finite]
    exact iInf_le_of_le α (iInf_le_of_le β (iInf_le_of_le h le_rfl))
  have hfin := ((hb m (fun _ => 1) (by simp)).trans_lt ENNReal.ofReal_lt_top).ne
  apply le_antisymm
  · rw [ENNReal.le_ofReal_iff_toReal_le hfin
      ((uncondNorm_nonneg m ψ φ).trans (uncondNorm_le_rescalingCost m ψ φ))]
    apply le_csInf (factorCost_nonempty m ψ φ)
    rintro _ ⟨α, β, h, rfl⟩
    exact (ENNReal.le_ofReal_iff_toReal_le hfin
      ((besselBound_nonneg (𝕜 := 𝕜) (fun i => α i • φ i)).trans
        (le_max_left _ _))).mp (hb α β h)
  · refine le_iInf fun α => le_iInf fun β => le_iInf fun h => ?_
    rw [bessel_finite, bessel_finite, ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal (rescalingCost_le_factor m ψ φ α β h)

/-- Coordinate tests are unchanged by an orthonormal change of Hilbert space. -/
lemma tests_isometry [Fintype ι] {d : ℕ} (f : ι → E) (U : E ≃ₗᵢ[𝕜] Euc 𝕜 d) :
    tests 𝕜 f = exactSphereHull (fun i => U (f i)) := by
  unfold tests exactSphereHull
  congr 1
  ext u
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨U x, by rw [mem_sphere, dist_zero_right, U.norm_map, hx], ?_⟩
    funext i
    change ‖inner 𝕜 (U (f i)) (U x)‖ ^ 2 = u i
    rw [U.inner_map_map, he i]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨U.symm y, by simpa [mem_sphere, dist_zero_right] using hy, ?_⟩
    intro i
    change ‖inner 𝕜 (U (f i)) y‖ ^ 2 = ‖inner 𝕜 (f i) (U.symm y)‖ ^ 2
    rw [← U.inner_map_map (f i) (U.symm y), U.apply_symm_apply]

/-- On the sphere hull, the product-root and separate-root formulas agree. -/
lemma dual_sum [Fintype ι] {d : ℕ} (m : ι → 𝕜) (f : ι → Euc 𝕜 d)
    {u : ι → ℝ} (hu : u ∈ exactSphereHull f) (v : ι → ℝ) :
    dualMass m u v = ∑ i, ‖m i‖ * Real.sqrt (u i * v i) := by
  have hsub : exactSphereHull f ⊆ momentHull (𝕜 := 𝕜) f := by
    unfold exactSphereHull momentHull
    exact (convexHull_mono (Set.image_mono sphere_subset_closedBall)).trans subset_closure
  have hu' := hsub hu
  unfold dualMass geoMass
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.sqrt_mul (momentHull_nonneg (𝕜 := 𝕜) f hu' i), mul_assoc]

/-- Lemma 2.1. For finite active families the dual cost is an attained maximum. -/
theorem lemma_2_1 [Fintype ι] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    [Nontrivial E] [Nontrivial F] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F)
    (hactive : ∀ i, m i ≠ 0 ∧ ψ i ≠ 0 ∧ φ i ≠ 0) :
    IsGreatest {b : ℝ≥0∞ | ∃ u ∈ tests 𝕜 φ, ∃ v ∈ tests 𝕜 ψ,
      b = ENNReal.ofReal (∑ i, ‖m i‖ * Real.sqrt (u i * v i))} (balance m ψ φ) := by
  let U := (stdOrthonormalBasis 𝕜 E).repr
  let V := (stdOrthonormalBasis 𝕜 F).repr
  have hp : 0 < Module.finrank 𝕜 E := Module.finrank_pos
  have hq : 0 < Module.finrank 𝕜 F := Module.finrank_pos
  rw [balance_finite, bridgeCost m (isometricBridge ψ U) (isometricBridge φ V),
    tests_isometry ψ U, tests_isometry φ V]
  obtain ⟨u, hu, v, hv, he, hm⟩ :=
    actual_sphere_dual hp hq m (fun i => U (ψ i)) (fun i => V (φ i))
  rw [he]
  constructor
  · exact ⟨u, hu, v, hv, congrArg ENNReal.ofReal (dual_sum m _ hu v)⟩
  · rintro b ⟨u', hu', v', hv', rfl⟩
    rw [← dual_sum m _ hu' v']
    exact ENNReal.ofReal_le_ofReal (hm _ hu' _ hv')

/-- Matrix unit ball in the Euclidean operator norm. -/
def contraction {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) : Prop :=
  ∀ z : Fin l → ℂ, (∑ i, ‖∑ j, A i j * z j‖ ^ 2) ≤ ∑ j, ‖z j‖ ^ 2

/-- Completely bounded norm tested by all matrix contractions and amplified unit vectors. -/
def cbNorm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Fintype ι]
    (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂) : ℝ≥0∞ :=
  ⨆ l : ℕ, ⨆ (_ : 0 < l), ⨆ A : ι → Matrix (Fin l) (Fin l) ℂ,
    ⨆ (_ : ∀ n, contraction (A n)),
    ⨆ X : Fin l → H₁, ⨆ (_ : (∑ j, ‖X j‖ ^ 2) = 1),
    ⨆ Y : Fin l → H₂, ⨆ (_ : (∑ i, ‖Y i‖ ^ 2) = 1),
    ENNReal.ofReal ‖∑ n, m n * ∑ i, (∑ j, A n i j * inner ℂ (ψ n) (X j)) *
      conj (inner ℂ (φ n) (Y i))‖

/-- Euclidean operator associated to the matrix acting on the multiplicity coordinates. -/
def asOperator {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) :
    Euc ℂ l →L[ℂ] Euc ℂ l := A.toEuclideanLin.toContinuousLinearMap

/-- The row-sum inequality is precisely operator contractivity. -/
lemma contraction_iff {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) :
    contraction A ↔ ‖asOperator A‖ ≤ 1 := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h (fun j => z j)
  · intro h z
    let x : Euc ℂ l := WithLp.toLp 2 z
    have hx := ((asOperator A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg x))
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hx
    exact hx

/-- Every complex Euclidean contraction has matrix coordinates. -/
lemma matrix_of_contraction {l : ℕ} (T : Euc ℂ l →L[ℂ] Euc ℂ l) (h : ‖T‖ ≤ 1) :
    ∃ A : Matrix (Fin l) (Fin l) ℂ, contraction A ∧ asOperator A = T := by
  let A : Matrix (Fin l) (Fin l) ℂ := Matrix.toEuclideanLin.symm T.toLinearMap
  have he : asOperator A = T := by
    unfold asOperator A
    rw [LinearEquiv.apply_symm_apply] <;> rfl
  exact ⟨A, (contraction_iff A).mpr (he.symm ▸ h), he⟩

section ComplexFamilies

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Add one coordinate to make a unit tuple without decreasing any squared moment. -/
lemma pad_tuple [Fintype ι] [Nontrivial H₁] {J : Type} [Fintype J] (f : ι → H₁)
    (X : J → H₁) (hX : (∑ j, ‖X j‖ ^ 2) ≤ 1) :
    ∃ Z : Fin (Fintype.card (Option J)) → H₁,
      (∑ j, ‖Z j‖ ^ 2) = 1 ∧ ∀ i, ampMoment f X i ≤ ampMoment f Z i := by
  obtain ⟨u, hu, _⟩ := unit_normalization (𝕜 := ℂ) (0 : H₁)
  let d := 1 - ∑ j, ‖X j‖ ^ 2
  let W := fun j : Option J => j.elim ((Real.sqrt d : ℂ) • u) X
  let e := (Fintype.equivFin (Option J)).symm
  refine ⟨fun j => W (e j), ?_, ?_⟩
  · rw [e.sum_comp (fun j => ‖W j‖ ^ 2), Fintype.sum_option]
    simp only [W, Option.elim_none, Option.elim_some, norm_smul, hu, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (show 0 ≤ d from sub_nonneg.mpr hX)]
    unfold d
    ring
  · intro i
    unfold ampMoment
    rw [e.sum_comp (fun j => ‖inner ℂ (f i) (W j)‖ ^ 2), Fintype.sum_option]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Matrix tests bound every pair of unit-amplification moments from below. -/
lemma unit_dual_le_cb [Fintype ι] (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂)
    {l : ℕ} (hl : 0 < l) (X : Fin l → H₁) (Y : Fin l → H₂)
    (hX : (∑ j, ‖X j‖ ^ 2) = 1) (hY : (∑ j, ‖Y j‖ ^ 2) = 1) :
    ENNReal.ofReal (dualMass m (ampMoment φ Y) (ampMoment ψ X)) ≤ cbNorm m ψ φ := by
  obtain ⟨T, hT, he⟩ := amp_pair_attained m ψ φ X Y
  choose A hA ha using fun i => matrix_of_contraction (T i) (hT i)
  rw [← he, ← show (fun i => asOperator (A i)) = T from funext ha]
  unfold cbNorm
  exact le_iSup_of_le l (le_iSup_of_le hl (le_iSup_of_le A (le_iSup_of_le hA
    (le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le Y (le_iSup_of_le hY le_rfl)))))))

/-- The ball tests in the source are bounded by the unit matrix tests via padding. -/
lemma finite_cb_le [Fintype ι] [Nontrivial H₁] [Nontrivial H₂]
    (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂) :
    ENNReal.ofReal (finiteCB m ψ φ) ≤ cbNorm m ψ φ := by
  by_cases h : cbNorm m ψ φ = ⊤
  · rw [h]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal h]
  apply csSup_le (ampValues_nonempty m ψ φ)
  rintro _ ⟨J, hJ, A, X, Y, hA, hX, hY, rfl⟩
  obtain ⟨X', hX', hx⟩ := pad_tuple ψ X hX
  obtain ⟨Y', hY', hy⟩ := pad_tuple φ Y hY
  have hmono : dualMass m (ampMoment φ Y) (ampMoment ψ X) ≤
      dualMass m (ampMoment φ Y') (ampMoment ψ X') := by
    unfold dualMass geoMass
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hy i)) (norm_nonneg _))
      (Real.sqrt_le_sqrt (hx i)) (Real.sqrt_nonneg _) (by positivity)
  exact (amp_pair_bound m ψ φ A hA X Y).trans (hmono.trans
    ((ENNReal.ofReal_le_iff_le_toReal h).mp
      (unit_dual_le_cb m ψ φ (Fintype.card_pos) X' Y' hX' hY')))

end ComplexFamilies

/-- Proposition 4.1. The finite complex multiplier map has cb norm exactly B. -/
theorem proposition_4_1 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [Fintype ι] (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂) :
    cbNorm m ψ φ = balance m ψ φ := by
  rw [balance_finite]
  apply le_antisymm
  · refine iSup_le fun l => iSup_le fun _ => iSup_le fun A => iSup_le fun hA =>
      iSup_le fun X => iSup_le fun hX => iSup_le fun Y => iSup_le fun hY => ?_
    apply ENNReal.ofReal_le_ofReal
    exact ampValues_bound m ψ φ _ ⟨Fin l, inferInstance, (fun i => asOperator (A i)),
      X, Y, (fun i => (contraction_iff _).mp (hA i)), hX.le, hY.le, rfl⟩
  · by_cases hz : (∀ i, ψ i = 0) ∨ (∀ i, φ i = 0)
    · rw [vanishing_side_cost m ψ φ hz, ENNReal.ofReal_zero]
      exact bot_le
    push Not at hz
    obtain ⟨i, hi⟩ := hz.1
    obtain ⟨j, hj⟩ := hz.2
    letI : Nontrivial H₁ := ⟨⟨ψ i, 0, hi⟩⟩
    letI : Nontrivial H₂ := ⟨⟨φ j, 0, hj⟩⟩
    rw [← finiteCB_eq_cost]
    exact finite_cb_le m ψ φ

/-- Sphere tests are included in the finite closed-ball tests. -/
lemma c_finite_le [Fintype ι] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) :
    unconditional m ψ φ ≤ ENNReal.ofReal (uncondNorm m ψ φ) := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
    (f := fun i => ‖m i‖ * ‖inner 𝕜 (ψ i) x‖ * ‖inner 𝕜 (φ i) y‖)
    (s := Finset.univ) (fun _ _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (uncondSum_le_norm m ψ φ hx.le hy.le)

/-- A subfamily has no larger squared analysis bound. -/
lemma subfamily_bessel (e : ι → ℕ) (he : Function.Injective e) (f : ℕ → E) :
    bessel 𝕜 (fun i => f (e i)) ≤ seriesBessel (𝕜 := 𝕜) f := by
  refine iSup_le fun x => iSup_le fun hx => ?_
  apply (ENNReal.tsum_comp_le_tsum_of_injective he
    (fun j => ENNReal.ofReal (‖inner 𝕜 (f j) x‖ ^ 2))).trans
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply le_iSup_of_le s
  apply ENNReal.ofReal_le_ofReal
  have h := besselSum_le_bound (𝕜 := 𝕜) (fun j : s => f j.val) (x := x) hx.le
  unfold besselSum momentVector at h
  rw [Finset.univ_eq_attach] at h
  exact (Finset.sum_attach s (fun j => ‖inner 𝕜 (f j) x‖ ^ 2)).symm.le.trans h

/-- Zero extension along an injection does not enlarge the unconditional norm. -/
lemma extension_c (e : ι → ℕ) (he : Function.Injective e)
    (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) :
    seriesC (Function.extend e m 0) (Function.extend e ψ 0) (Function.extend e φ 0) ≤
      unconditional m ψ φ := by
  let a := Function.extend e m 0
  let b := Function.extend e ψ 0
  let c := Function.extend e φ 0
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI : Subsingleton E := hE
    apply iSup_le
    intro s
    have hzero : uncondNorm (fun i : s => a i.val) (fun i => b i.val) (fun i => c i.val) ≤ 0 := by
      apply uncondNorm_le
      intro x y _ _
      simp [uncondSum, Subsingleton.elim x 0]
    exact (ENNReal.ofReal_eq_zero.mpr hzero).le.trans bot_le
  rcases subsingleton_or_nontrivial F with hF | hF
  · letI : Subsingleton F := hF
    apply iSup_le
    intro s
    have hzero : uncondNorm (fun i : s => a i.val) (fun i => b i.val) (fun i => c i.val) ≤ 0 := by
      apply uncondNorm_le
      intro x y _ _
      simp [uncondSum, Subsingleton.elim y 0]
    exact (ENNReal.ofReal_eq_zero.mpr hzero).le.trans bot_le
  letI : Nontrivial E := hE
  letI : Nontrivial F := hF
  change seriesC a b c ≤ _
  rw [seriesC_eq_original]
  refine iSup_le fun x => iSup_le fun y => ?_
  have hx : ‖x.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using x.property
  have hy : ‖y.val‖ = 1 := by simpa [mem_sphere, dist_zero_right] using y.property
  let g := fun j => ENNReal.ofReal
    (‖a j‖ * ‖inner 𝕜 (b j) x.val‖ * ‖inner 𝕜 (c j) y.val‖)
  have hs : Function.support g ⊆ Set.range e := by
    intro j hj
    by_contra h
    have ha : a j = 0 := Function.extend_apply' (f := e) m 0 j h
    exact hj (by simp [g, ha])
  change (∑' j, g j) ≤ _
  rw [← he.tsum_eq hs]
  refine le_iSup_of_le x.val (le_iSup_of_le hx (le_iSup_of_le y.val (le_iSup_of_le hy ?_)))
  simp only [g, a, b, c, he.extend_apply, le_refl]

/-- Transfer a uniform sequence bound to any countable family, including empty families. -/
lemma reindex_upper [Countable ι] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) (K : ℝ)
    (h : ∀ (a : ℕ → 𝕜) (b : ℕ → E) (c : ℕ → F),
      seriesCost a b c ≤ ENNReal.ofReal K * seriesC a b c) :
    balance m ψ φ ≤ ENNReal.ofReal K * unconditional m ψ φ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let a := Function.extend e m 0
  let b := Function.extend e ψ 0
  let c := Function.extend e φ 0
  refine le_trans ?_ ((h a b c).trans (mul_le_mul_right (extension_c e he m ψ φ) _))
  apply le_sInf
  rintro _ ⟨α, β, hfac, rfl⟩
  have hf' : ∀ i, α (e i) * conj (β (e i)) = m i := by
    intro i
    exact (hfac (e i)).trans (he.extend_apply m 0 i)
  refine iInf_le_of_le (α ∘ e) (iInf_le_of_le (β ∘ e) (iInf_le_of_le hf' ?_))
  exact max_le_max
    (by simpa only [c, he.extend_apply, Function.comp_apply] using
      subfamily_bessel (𝕜 := 𝕜) e he (fun j => α j • c j))
    (by simpa only [b, he.extend_apply, Function.comp_apply] using
      subfamily_bessel (𝕜 := 𝕜) e he (fun j => β j • b j))

/-- A finite testing coefficient also controls the real-valued closed-ball costs. -/
lemma coefficient_test {K : ℝ} (hK : 0 ≤ K) {dims : Option (ℕ × ℕ)}
    (h : bound 𝕜 dims Finite K) (p q : ℕ) (hd : dimensions 𝕜 (Euc 𝕜 p) (Euc 𝕜 q) dims)
    (n l : ℕ) (m : Fin l × Fin n → 𝕜) (ψ : Fin l × Fin n → Euc 𝕜 p)
    (φ : Fin l × Fin n → Euc 𝕜 q) :
    rescalingCost m ψ φ ≤ K * uncondNorm m ψ φ := by
  have hc := c_finite_le m ψ φ
  have hb := h (Euc 𝕜 p) (Euc 𝕜 q) hd (Fin l × Fin n) inferInstance m ψ φ
    (hc.trans_lt ENNReal.ofReal_lt_top)
  have hr := hb.trans (mul_le_mul_right hc _)
  rw [balance_finite, ← ENNReal.ofReal_mul hK] at hr
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (uncondNorm_nonneg m ψ φ))).mp hr

/-- Finite tests are included in the countable class. -/
lemma finite_of_countable {K : ℝ} {dims : Option (ℕ × ℕ)}
    (h : bound 𝕜 dims Countable K) : bound 𝕜 dims Finite K := by
  intro H₁ H₂ _ _ _ _ _ _ hd I hI
  letI := hI
  exact h H₁ H₂ hd I inferInstance

/-- Finite witnesses suffice for the lower half of both least-constant claims. -/
lemma optimal_of_bounds {K : ℝ} {dims : Option (ℕ × ℕ)} (hK : 0 ≤ K)
    (hu : bound 𝕜 dims Countable K)
    (hl : ∀ L : ℝ, 0 ≤ L → bound 𝕜 dims Finite L → K ≤ L) :
    optimal 𝕜 dims K := by
  exact ⟨⟨⟨hK, hu⟩, fun {L} h => hl L h.1 (finite_of_countable h.2)⟩,
    ⟨⟨hK, finite_of_countable hu⟩, fun {L} h => hl L h.1 h.2⟩⟩

section CoordinateTransport

variable {𝕝 : Type} [RCLike 𝕝] {d : ℕ}

/-- Coordinatewise scalar-field transport in the Euclidean norm. -/
def coord (e : 𝕜 ≃+* 𝕝) (x : Euc 𝕜 d) : Euc 𝕝 d :=
  WithLp.toLp 2 (fun i => e (x i))

/-- A norm-preserving field equivalence preserves Euclidean lengths. -/
lemma coord_norm (e : 𝕜 ≃+* 𝕝) (hn : ∀ a, ‖e a‖ = ‖a‖) (x : Euc 𝕜 d) :
    ‖coord e x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t ^ 2) (hn (x i))

/-- Coordinate transport is an isometry. -/
lemma coord_isometry (e : 𝕜 ≃+* 𝕝) (hn : ∀ a, ‖e a‖ = ‖a‖) :
    Isometry (coord (d := d) e) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have hsub : coord e x - coord e y = coord e (x - y) := by
    exact PiLp.ext fun i => (map_sub e (x i) (y i)).symm
  rw [dist_eq_norm, dist_eq_norm, hsub, coord_norm e hn]

/-- The Euclidean pairing commutes with a conjugation-preserving field equivalence. -/
lemma coord_inner (e : 𝕜 ≃+* 𝕝) (hc : ∀ a, e (conj a) = conj (e a))
    (x y : Euc 𝕜 d) :
    e (inner 𝕜 x y) = inner 𝕝 (coord e x) (coord e y) := by
  change e (∑ i, y i * conj (x i)) = ∑ i, e (y i) * conj (e (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc]

/-- Transport the concrete probability law including both moment identities. -/
lemma law_transport (e : 𝕜 ≃+* 𝕝) (hn : ∀ a, ‖e a‖ = ‖a‖)
    (hc : ∀ a, e (conj a) = conj (e a)) (A : SphereLaw 𝕝 d) :
    ∃ B : SphereLaw 𝕜 d, B.μ = A.μ := by
  have hn' (a : 𝕝) : ‖e.symm a‖ = ‖a‖ := by
    rw [← hn (e.symm a), e.apply_symm_apply]
  have he (x : Euc 𝕝 d) : coord e (coord e.symm x) = x := by
    exact PiLp.ext fun i => e.apply_symm_apply (x i)
  have hi (x : Euc 𝕜 d) (y : Euc 𝕝 d) :
      ‖inner 𝕜 x (coord e.symm y)‖ = ‖inner 𝕝 (coord e x) y‖ := by
    rw [← hn (inner 𝕜 _ _), coord_inner e hc, he]
  refine ⟨⟨A.D, A.hD, fun u => coord e.symm (A.sample u),
    (coord_isometry e.symm hn').continuous.comp A.sample_cont,
    fun u => (coord_norm e.symm hn' _).trans (A.sample_norm u),
    A.μ, A.μ_pos, ?_, ?_⟩, rfl⟩
  · intro x
    simp_rw [hi]
    rw [A.first_moment, coord_norm e hn]
  · intro x
    simp_rw [hi]
    rw [A.second_moment, coord_norm e hn]

end CoordinateTransport

/-- Identification of the real mean in the arbitrary realization of the scalar field. -/
lemma mean_real (h : (RCLike.I : 𝕜) = 0) {d : ℕ} (hd : 0 < d) :
    sphereMean 𝕜 d = (realLaw d hd).μ := by
  rw [sphereMean, if_pos h, realLaw_mu_formula, gaussExpectedNorm_gamma hd] <;> rfl

/-- Identification of the complex mean in the arbitrary realization of the scalar field. -/
lemma mean_complex (h : (RCLike.I : 𝕜) ≠ 0) {d : ℕ} (hd : 0 < d) :
    sphereMean 𝕜 d = (complexLaw d hd).μ := by
  rw [sphereMean, if_neg h, complex_mu_formula_exact hd, complex_gaussNorm_gamma hd] <;> rfl

/-- Realize the required first moment in every RCLike field. -/
lemma realize_mean (𝕜 : Type) [RCLike 𝕜] {d : ℕ} (hd : 0 < d) :
    ∃ A : SphereLaw 𝕜 d, A.μ = sphereMean 𝕜 d := by
  by_cases h : (RCLike.I : 𝕜) = 0
  · rw [mean_real h hd]
    refine law_transport (RCLike.realRingEquiv h) ?_ ?_ (realLaw d hd)
    · exact fun a => (RCLike.realLinearIsometryEquiv h).norm_map a
    · intro a
      change RCLike.re (conj a) = conj (RCLike.re a)
      simp
  · have hI := (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left h
    rw [mean_complex h hd]
    refine law_transport (RCLike.complexRingEquiv hI) ?_ ?_ (complexLaw d hd)
    · exact fun a => (RCLike.complexLinearIsometryEquiv hI).norm_map a
    · intro a
      change (RCLike.re (conj a) : ℂ) + (RCLike.im (conj a) : ℂ) * Complex.I =
        conj ((RCLike.re a : ℂ) + (RCLike.im a : ℂ) * Complex.I)
      simp [mul_neg, neg_mul]

/-- Finite-dimensional constants are dominated by the dimension-free coefficient. -/
lemma fixed_le_universal (𝕜 : Type) [RCLike 𝕜] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    fixedConstant 𝕜 p q ≤ universalConstant 𝕜 := by
  by_cases h : (RCLike.I : 𝕜) = 0
  · have hh := realDimension_le_universal hp hq
    rw [sharpConstant_eq_paper] at hh
    rw [fixedConstant, mean_real h hp, mean_real h hq, universalConstant, if_pos h]
    exact hh
  · have hh := complexDimension_le_universal hp hq
    rw [sharpConstant_eq_paper] at hh
    rw [fixedConstant, mean_complex h hp, mean_complex h hq, universalConstant, if_neg h]
    exact hh

/-- Square dimensions approach the universal ratio in both field cases. -/
lemma fixed_limit (𝕜 : Type) [RCLike 𝕜] :
    Filter.Tendsto (fun n : ℕ => fixedConstant 𝕜 (n+1) (n+1)) Filter.atTop
      (nhds (universalConstant 𝕜)) := by
  by_cases h : (RCLike.I : 𝕜) = 0
  · rw [universalConstant, if_pos h]
    apply realSquare_sharp_limit.congr
    intro n
    change sharpConstant (realLaw (n+1) (Nat.succ_pos n)) (realLaw (n+1) (Nat.succ_pos n)) =
      fixedConstant 𝕜 (n+1) (n+1)
    rw [sharpConstant_eq_paper, fixedConstant, mean_real h (Nat.succ_pos n)] <;> rfl
  · rw [universalConstant, if_neg h]
    apply complexSquare_sharp_limit.congr
    intro n
    change sharpConstant (complexLaw (n+1) (Nat.succ_pos n)) (complexLaw (n+1) (Nat.succ_pos n)) =
      fixedConstant 𝕜 (n+1) (n+1)
    rw [sharpConstant_eq_paper, fixedConstant, mean_complex h (Nat.succ_pos n)] <;> rfl

/-- Tests in the two coordinate spaces force the finite-dimensional constant. -/
lemma finite_lower {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {dims : Option (ℕ × ℕ)} {K : ℝ} (hK : 0 ≤ K) (h : bound 𝕜 dims Finite K)
    (hd : dimensions 𝕜 (Euc 𝕜 p) (Euc 𝕜 q) dims) :
    fixedConstant 𝕜 p q ≤ K := by
  obtain ⟨A, ha⟩ := realize_mean 𝕜 hp
  obtain ⟨B, hb⟩ := realize_mean 𝕜 hq
  rw [fixedConstant, ← ha, ← hb]
  exact fixed_dimension_sharp hp hq A B
    (LinearIsometryEquiv.refl 𝕜 (Euc 𝕜 p)) (LinearIsometryEquiv.refl 𝕜 (Euc 𝕜 q))
    hK (coefficient_test hK h p q hd)

/-- Fixed dimensions give the optimal coefficient on all countable and finite tests. -/
lemma fixed_optimal (𝕜 : Type) [RCLike 𝕜] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    optimal 𝕜 (some (p, q)) (fixedConstant 𝕜 p q) := by
  obtain ⟨A, ha⟩ := realize_mean 𝕜 hp
  obtain ⟨B, hb⟩ := realize_mean 𝕜 hq
  have he : fixedConstant 𝕜 p q = R369.Kpq p q A.μ B.μ := by
    rw [ha, hb] <;> rfl
  apply optimal_of_bounds
  · rw [he]
    exact (R369.Kpq_pos hp hq A.μ_pos B.μ_pos).le
  · intro H₁ H₂ _ _ _ _ _ _ hd I hI m ψ φ _
    change FiniteDimensional 𝕜 H₁ ∧ FiniteDimensional 𝕜 H₂ ∧
      Module.finrank 𝕜 H₁ = p ∧ Module.finrank 𝕜 H₂ = q at hd
    obtain ⟨h₁, h₂, hd₁, hd₂⟩ := hd
    letI : FiniteDimensional 𝕜 H₁ := h₁
    letI : FiniteDimensional 𝕜 H₂ := h₂
    letI : Countable I := hI
    let U := ((stdOrthonormalBasis 𝕜 H₁).reindex (finCongr hd₁)).repr
    let V := ((stdOrthonormalBasis 𝕜 H₂).reindex (finCongr hd₂)).repr
    rw [he]
    exact reindex_upper m ψ φ _ (fixed_dimension_countable_upper hp hq A B U V)
  · intro K hK h
    exact finite_lower hp hq hK h ⟨inferInstance, inferInstance,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin⟩

/-- On arbitrary finite families compress both spans before comparing the constants. -/
lemma finite_universal_upper [Fintype ι] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) :
    rescalingCost m ψ φ ≤ universalConstant 𝕜 * uncondNorm m ψ φ := by
  by_cases hz : (∀ i, ψ i = 0) ∨ (∀ i, φ i = 0)
  · rw [vanishing_side_cost m ψ φ hz]
    exact mul_nonneg (by unfold universalConstant; split <;> positivity) (uncondNorm_nonneg m ψ φ)
  push Not at hz
  obtain ⟨p, hp, ψ', ⟨U⟩⟩ := finiteCompression (𝕜 := 𝕜) ψ hz.1
  obtain ⟨q, hq, φ', ⟨V⟩⟩ := finiteCompression (𝕜 := 𝕜) φ hz.2
  obtain ⟨A, ha⟩ := realize_mean 𝕜 hp
  obtain ⟨B, hb⟩ := realize_mean 𝕜 hq
  rw [bridgeCost m U V, bridgeUncond m U V]
  have hu := fixed_dimension_finite_upper hp hq A B
    (LinearIsometryEquiv.refl 𝕜 (Euc 𝕜 p)) (LinearIsometryEquiv.refl 𝕜 (Euc 𝕜 q)) m ψ' φ'
  rw [ha, hb] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (fixed_le_universal 𝕜 hp hq)
    (uncondNorm_nonneg m ψ' φ'))

/-- Theorem 1.1. Sharp constants over both fields in fixed and arbitrary dimensions. -/
theorem theorem_1_1 (𝕜 : Type) [RCLike 𝕜] :
    (∀ p q : ℕ, 0 < p → 0 < q →
      optimal 𝕜 (some (p,q)) (fixedConstant 𝕜 p q)) ∧
    optimal 𝕜 none (universalConstant 𝕜) := by
  have hK : 0 ≤ universalConstant 𝕜 := by unfold universalConstant; split <;> positivity
  refine ⟨fun _ _ hp hq => fixed_optimal 𝕜 hp hq, optimal_of_bounds hK ?_ ?_⟩
  · intro H₁ H₂ _ _ _ _ _ _ _ I hI m ψ φ _
    letI : Countable I := hI
    apply reindex_upper
    intro a b c
    exact countable_upper_of_finite a b c hK (fun _ => finite_universal_upper _ _ _)
  · intro K hK' h
    exact le_of_tendsto' (fixed_limit 𝕜) (fun n =>
      finite_lower (Nat.succ_pos n) (Nat.succ_pos n) hK' h trivial)

end PalomarR369
