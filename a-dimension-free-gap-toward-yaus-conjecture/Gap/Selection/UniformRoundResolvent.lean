module

public import Gap.Selection.UnitMaximum
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

theorem restrict_norm_le_shifted_load {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (f : SmoothSphereTests n) :
    ‖smoothUnitRestrict n f‖ ≤ a⁻¹ * ‖shiftedUnitLoad a b f‖ := by
  have hUpper (g : SmoothSphereTests n) (x : RoundSphere n) :
      g.val x.val ≤ a⁻¹ * ‖shiftedUnitLoad a b g‖ := by
    let G := smoothUnitRestrict n g
    obtain ⟨q, hq⟩ := G.continuous.exists_forall_ge' x
      (by simp [cocompact_eq_bot])
    have hΔ := round_laplacian_nonpos_of_max (SmoothSphereTests.smooth g) q hq
    have hLoad := (shiftedUnitLoad a b g).norm_coe_le_norm q
    rw [shiftedUnitLoad_apply, Real.norm_eq_abs] at hLoad
    have hA : a * g.val q.val ≤ ‖shiftedUnitLoad a b g‖ :=
      calc
        _ ≤ a * g.val q.val - b * roundLaplacian g.val q.val :=
          by linarith only [mul_nonpos_of_nonneg_of_nonpos hb hΔ]
        _ ≤ _ := (le_abs_self _).trans hLoad
    have hqBound : g.val q.val ≤ a⁻¹ * ‖shiftedUnitLoad a b g‖ := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hA)
    exact (hq x).trans hqBound
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := hUpper (-f) x
    rw [map_neg, norm_neg] at h
    exact neg_le.mp h
  · exact hUpper f x

/-- The genuine constant-coefficient resolvent in the supremum norm,
extended from the dense range of smooth spherical loads. -/
def uniformRoundResolvent (n : ℕ) (a b : ℝ) :
    C(RoundSphere n, ℝ) →L[ℝ] C(RoundSphere n, ℝ) :=
  (smoothUnitRestrict n).extendOfNorm (shiftedUnitLoad a b)

theorem uniformRoundResolvent_load {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (f : SmoothSphereTests n) :
    uniformRoundResolvent n a b (shiftedUnitLoad a b f) = smoothUnitRestrict n f :=
  LinearMap.extendOfNorm_eq (denseRange_shiftedUnitLoad ha hb)
    ⟨a⁻¹, restrict_norm_le_shifted_load ha hb⟩ f

theorem norm_uniformRoundResolvent_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ‖uniformRoundResolvent n a b‖ ≤ a⁻¹ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_shiftedUnitLoad ha hb)
    (inv_nonneg.mpr ha.le) (restrict_norm_le_shifted_load ha hb)

end YauGap.Selection
