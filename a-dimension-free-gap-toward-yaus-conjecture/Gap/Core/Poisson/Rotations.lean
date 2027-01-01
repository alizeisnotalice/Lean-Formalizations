module
public import Gap.Core.Poisson.Inverse

/-! # Orthogonal equivariance of the normalized Poisson inverse -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

variable (e : Amb n ≃ₗᵢ[ℝ] Amb n)

def rotate (f : SmoothSphereTests n) : SmoothSphereTests n :=
  ⟨f.val ∘ e,(SmoothSphereTests.smooth f).comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff⟩

theorem rotate_load (p : InputPair n) :
    precompUnitIso e (load n p) = load n (rotate e p.1,p.2) := by
  rw [load_apply,load_apply,map_add,map_smul,precompUnitIso_one]
  apply congrArg (· + p.2 • (1:UnitValues n))
  ext z
  exact (roundLaplacian_precomp_iso e (SmoothSphereTests.smooth p.1) z.val).symm

theorem rotate_avg (g : UnitValues n) :
    roundAverage n (precompUnitIso e g) = roundAverage n g := by
  have hc : IsClosed {g | roundAverage n (precompUnitIso e g) = roundAverage n g} :=
    isClosed_eq ((roundAverage n).continuous.comp (precompUnitIso e).continuous)
      (roundAverage n).continuous
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [rotate_load,avg_load,avg_load]

theorem rotate_center (g : UnitValues n) :
    centerRoundMap n (precompUnitIso e g) = precompUnitIso e (centerRoundMap n g) := by
  ext z
  change centerRoundMap n (precompUnitIso e g) z = centerRoundMap n g (unitSiteRotate e z)
  rw [centerRoundMap_apply,centerRoundMap_apply,rotate_avg]
  rfl

theorem inverse_rotate (hn : 0 < n) (g : UnitValues n) :
    inverse n (precompUnitIso e g) = precompUnitIso e (inverse n g) := by
  have hc : IsClosed {g | inverse n (precompUnitIso e g) = precompUnitIso e (inverse n g)} :=
    isClosed_eq ((inverse n).continuous.comp (precompUnitIso e).continuous)
      ((precompUnitIso e).continuous.comp (inverse n).continuous)
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [rotate_load,inverse_load hn,inverse_load hn,← rotate_center]
  rfl

end YauGap.Poisson
