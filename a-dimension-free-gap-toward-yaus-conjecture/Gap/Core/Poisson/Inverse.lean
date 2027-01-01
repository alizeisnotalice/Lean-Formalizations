module
public import Gap.Core.Poisson.Scale

/-! # The inverse of the centered Laplacian on continuous inputs -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

abbrev InputPair (n : ℕ) := SmoothSphereTests n × ℝ

def load (n : ℕ) : InputPair n →ₗ[ℝ] UnitValues n :=
  (roundLaplaceLinear n).comp (LinearMap.fst ℝ _ _) +
    (LinearMap.snd ℝ (SmoothSphereTests n) ℝ).smulRight 1

def value (n : ℕ) : InputPair n →ₗ[ℝ] UnitValues n :=
  (centerRoundMap n).toLinearMap.comp ((smoothUnitRestrict n).comp (LinearMap.fst ℝ _ _))

theorem load_apply (p : InputPair n) :
    load n p = roundLaplaceLinear n p.1 + p.2 • 1 := rfl

theorem center_load (p : InputPair n) : centerRoundMap n (load n p) = roundLaplaceLinear n p.1 := by
  rw [load_apply,map_add,centerRoundMap_roundLaplaceLinear,map_smul]
  have he : centerRoundMap n 1 = 0 := by
    ext x
    rw [centerRoundMap_apply,roundAverage_one]
    simp
  rw [he,smul_zero,add_zero]

theorem avg_load (p : InputPair n) : roundAverage n (load n p) = p.2 := by
  rw [load_apply,map_add,roundAverage_roundLaplaceLinear,map_smul,roundAverage_one]
  simp

theorem dense_load (n : ℕ) : DenseRange (load n) := by
  intro g
  obtain ⟨f,hf⟩ := exists_laplace_approximants (centerRoundMap n g) (roundAverage_centerRoundMap g)
  have hlim := hf.add_const (roundAverage n g • (1 : UnitValues n))
  have he : centerRoundMap n g + roundAverage n g • 1 = g :=
    sub_add_cancel _ _
  rw [he] at hlim
  exact mem_closure_of_tendsto hlim (Eventually.of_forall
    fun j => ⟨(f j, roundAverage n g),rfl⟩)

theorem value_bound (hn : 0 < n) : ∃ C : ℝ, ∀ p : InputPair n, ‖value n p‖ ≤ C * ‖load n p‖ := by
  obtain ⟨D,hD,h⟩ := norm_center hn
  refine ⟨D * ‖centerRoundMap n‖,?_⟩
  intro p
  have hi := (centerRoundMap n).le_opNorm (load n p)
  rw [center_load] at hi
  rw [mul_assoc]
  exact (h p.1).trans (mul_le_mul_of_nonneg_left hi hD.le)

/-- This inverse removes the constant component and uses a zero-mean
normalization for the output. -/
def inverse (n : ℕ) : UnitValues n →L[ℝ] UnitValues n :=
  (value n).extendOfNorm (load n)

theorem inverse_load (hn : 0 < n) (p : InputPair n) :
    inverse n (load n p) = centerRoundMap n (smoothUnitRestrict n p.1) :=
  LinearMap.extendOfNorm_eq (dense_load n) (value_bound hn) p

theorem inverse_lap (hn : 0 < n) (f : SmoothSphereTests n) :
    inverse n (roundLaplaceLinear n f) = centerRoundMap n (smoothUnitRestrict n f) := by
  simpa only [load_apply,zero_smul,add_zero] using inverse_load hn (f,0)

theorem inverse_centered (hn : 0 < n) (g : UnitValues n) : roundAverage n (inverse n g) = 0 := by
  have hclosed : IsClosed {g | roundAverage n (inverse n g) = 0} :=
    isClosed_eq ((roundAverage n).continuous.comp (inverse n).continuous) continuous_const
  refine (dense_load n).induction_on g hclosed ?_
  intro p
  rw [inverse_load hn,roundAverage_centerRoundMap]

end YauGap.Poisson
