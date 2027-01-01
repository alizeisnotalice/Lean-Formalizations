module
public import Gap.Core.Poisson.Smooth
public import Gap.Geometry.HeatTraceCommutation

/-! # Self-adjointness and the weak Poisson equation tested on the true sphere -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem avg_pair (hn : 0 < n) (f g : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n f * smoothUnitRestrict n g) =
      n * ∫ y, lapS (physicalSmoothTest n f) y * physicalSmoothTest n g y ∂round n := by
  let H := fun y => (n:ℝ) * (lapS (physicalSmoothTest n f) y * physicalSmoothTest n g y)
  have hc : Continuous H := continuous_const.mul
    ((Geometry.contDiff_lapS (smooth_physicalSmoothTest n f)).continuous.mul
      (smooth_physicalSmoothTest n g).continuous)
  have he : roundLaplaceLinear n f * smoothUnitRestrict n g = unitPhysicalCoefficient n H hc := by
    ext q
    change roundLaplaceLinear n f q * smoothUnitRestrict n g q =
      (n:ℝ)*(lapS (physicalSmoothTest n f) (radial n q) * physicalSmoothTest n g (radial n q))
    rw [rescale_lap hn,rescale hn,mul_assoc]
  rw [he,average_dilation hc]
  exact integral_const_mul _ _

theorem lap_pair (hn : 0 < n) (f g : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n f * smoothUnitRestrict n g) =
      roundAverage n (smoothUnitRestrict n f * roundLaplaceLinear n g) := by
  rw [mul_comm (smoothUnitRestrict n f),avg_pair hn,avg_pair hn,
    round_lap_pair_symm hn (smooth_physicalSmoothTest n f) (smooth_physicalSmoothTest n g)]
  simp only [mul_comm]

theorem avg_center_pair (g : UnitValues n) (f : SmoothSphereTests n) :
    roundAverage n (centerRoundMap n g * roundLaplaceLinear n f) =
      roundAverage n (g * roundLaplaceLinear n f) := by
  change roundAverage n ((g - roundAverage n g • (1 : UnitValues n)) * _) = _
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,roundAverage_roundLaplaceLinear,smul_zero,
    sub_zero]

theorem weak_eq (hn : 0 < n) (g : UnitValues n) (f : SmoothSphereTests n) :
    roundAverage n (centerRoundMap n g * smoothUnitRestrict n f) =
      roundAverage n (inverse n g * roundLaplaceLinear n f) := by
  have hc : IsClosed {g | roundAverage n (centerRoundMap n g * smoothUnitRestrict n f) =
      roundAverage n (inverse n g * roundLaplaceLinear n f)} :=
    isClosed_eq ((roundAverage n).continuous.comp ((centerRoundMap n).continuous.mul continuous_const))
      ((roundAverage n).continuous.comp ((inverse n).continuous.mul continuous_const))
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [center_load,inverse_load hn,avg_center_pair,lap_pair hn]

theorem lap_eq_of_inverse (hn : 0 < n) {g : UnitValues n} (hg : roundAverage n g = 0)
    {u : SmoothSphereTests n} (hu : smoothUnitRestrict n u = inverse n g) (v : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n u * smoothUnitRestrict n v) =
      roundAverage n (g * smoothUnitRestrict n v) := by
  have hc : centerRoundMap n g = g :=
    ContinuousMap.ext fun z => by rw [centerRoundMap_apply,hg,sub_zero]
  rw [lap_pair hn,hu,← weak_eq hn,hc]

end YauGap.Poisson
