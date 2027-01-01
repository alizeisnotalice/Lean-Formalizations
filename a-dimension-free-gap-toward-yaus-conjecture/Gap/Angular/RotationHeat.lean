module

public import Gap.Angular.PoissonHeatApproximation
public import Gap.Angular.CompactMomentLimit
public import Gap.Angular.RotationFlowMoments
public import Gap.Angular.CoordinateMomentUniqueness

open MeasureTheory Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator MeasureTheory

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)
local notation "TensorMatrix" k => Matrix (Fin k → ι) (Fin k → ι) ℝ

/-- The represented Casimir generator with the radius normalization used
for `S^{n+1}(√n)`. Every unoriented plane is included twice. -/
noncomputable def representedRotationGenerator
    (b : OrthonormalBasis ι ℝ H) (n : ℝ) (k : ℕ) : TensorMatrix k :=
  (1/(2*n)) • ∑ p : ι × ι, (coordinateMomentGenerator b k (b p.1) (b p.2))^2

noncomputable def matrixEntryCLM {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ) :
    Matrix κ κ ℝ →L[ℝ] ℝ where
  toFun M := M a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem a b

theorem exists_rotationHeat_probability
    (b : OrthonormalBasis ι ℝ H) {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    ∃ μ : ProbabilityMeasure Γ, ∀ k,
      (∫ g, rotationMomentRepresentation b k g ∂(μ : Measure Γ)) =
        exp (t • representedRotationGenerator b n k) := by
  let index := Σ k : ℕ, (Fin k → ι) × (Fin k → ι)
  let steps : ι × ι → ℝ → Γ := fun p s ↦ coordinateRotation (b p.1) (b p.2) s
  let law : ℝ → ProbabilityMeasure Γ := poissonRotationApprox steps n t
  let tests (i : index) : C(Γ,ℝ) :=
    ⟨fun g ↦ rotationMomentRepresentation b i.1 g i.2.1 i.2.2,
      (continuous_rotationMomentRepresentation b i.1).matrix_elem i.2.1 i.2.2⟩
  let target (i : index) : ℝ := exp (t • representedRotationGenerator b n i.1) i.2.1 i.2.2
  have hT (i : index) :
      Tendsto (fun h ↦ ∫ g, tests i g ∂(law h : Measure Γ)) (𝓝[≠] (0 : ℝ)) (𝓝 (target i)) := by
    let K := i.1
    let ev := matrixEntryCLM i.2.1 i.2.2
    have hlim := poissonRotationApprox_moment_tendsto steps (rotationMomentRepresentation b K)
      (continuous_rotationMomentRepresentation b K)
      (fun p ↦ coordinateMomentGenerator b K (b p.1) (b p.2)) hn ht
      (fun p s ↦ coordinateRotation_moment_exp b K (b p.1) (b p.2) s)
    have hh := (ev.continuous.tendsto _).comp hlim
    have hEq (h : ℝ) : ev (∫ g, rotationMomentRepresentation b K g ∂((law h : ProbabilityMeasure Γ) : Measure Γ)) =
        ∫ g, tests i g ∂(law h : Measure Γ) :=
      (ev.integral_comp_comm ((continuous_rotationMomentRepresentation b K).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    simp_rw [← hEq]
    change Tendsto (ev ∘ fun h ↦ ∫ g, rotationMomentRepresentation b K g ∂(law h : Measure Γ)) _
      (𝓝 (ev (exp (t • representedRotationGenerator b n K))))
    exact hh
  obtain ⟨μ, hμ⟩ := compact_probability_moments law tests target hT
  refine ⟨μ, fun k ↦ ?_⟩
  ext a c
  let ev := matrixEntryCLM a c
  have hEq : ev (∫ g, rotationMomentRepresentation b k g ∂(μ : Measure Γ)) =
      ∫ g, tests ⟨k,a,c⟩ g ∂(μ : Measure Γ) :=
    (ev.integral_comp_comm ((continuous_rotationMomentRepresentation b k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  exact hEq.trans (hμ ⟨k,a,c⟩)

noncomputable def rotationHeatProbability (b : OrthonormalBasis ι ℝ H) (n : ℝ)
    (hn : 0 < n) (t : NNReal) : ProbabilityMeasure Γ :=
  Classical.choose (exists_rotationHeat_probability b hn (show 0 ≤ (t : ℝ) by positivity))

theorem rotationHeatProbability_moment (b : OrthonormalBasis ι ℝ H) {n : ℝ}
    (hn : 0 < n) (t : NNReal) (k : ℕ) :
    (∫ g, rotationMomentRepresentation b k g ∂(rotationHeatProbability b n hn t : Measure Γ)) =
      exp ((t : ℝ) • representedRotationGenerator b n k) :=
  Classical.choose_spec (exists_rotationHeat_probability b hn (show 0 ≤ (t : ℝ) by positivity)) k

/-- The convolution semigroup is determined by the coordinate tensor moments
using Stone–Weierstrass on the actual compact rotation group. -/
theorem rotationHeatProbability_convolution (b : OrthonormalBasis ι ℝ H) {n : ℝ}
    (hn : 0 < n) (s t : NNReal) :
    (rotationHeatProbability b n hn (s+t) : Measure Γ) =
      (rotationHeatProbability b n hn s : Measure Γ) ∗ₘ (rotationHeatProbability b n hn t : Measure Γ) := by
  apply rotation_probability_eq_of_moments b
  intro k
  let +nondep : NormedAlgebra ℚ (TensorMatrix k) := .restrictScalars ℚ ℝ (TensorMatrix k)
  rw [integral_mconv_representation _ (continuous_rotationMomentRepresentation b k),
    rotationHeatProbability_moment, rotationHeatProbability_moment, rotationHeatProbability_moment,
    NNReal.coe_add, add_smul, exp_add_of_commute
      (((Commute.refl (representedRotationGenerator b n k)).smul_left (s : ℝ)).smul_right (t : ℝ))]

end YauGap
