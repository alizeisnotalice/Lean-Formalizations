module

public import Gap.Geometry.RoundRoughSemigroup
public import Gap.Angular.TensorColumnEnergy

/-! # Dimension-independent Hilbert--Schmidt Jensen bounds on the actual heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem hsSq_eq_adjoint_trace (T : End n) :
    hsSq T = LinearMap.trace ℝ (Amb n) ((T.adjoint).comp T).toLinearMap := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [hsSq_eq_sum_columns, trace_in_orthonormal_basis e]
  apply Finset.sum_congr rfl
  intro i _
  change ‖T (e i)‖^2 = ⟪e i,T.adjoint (T (e i))⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem hsSq_rotateTensor (g : TensorRotationGroup n) (V : Amb n → End n) (x : Amb n) :
    hsSq (rotateTensor g V x) = hsSq (V ((g : End n) x)) := by
  let W := fun y => (V y).adjoint.comp (V y)
  have hE : (rotateTensor g V x).adjoint.comp (rotateTensor g V x) = rotateTensor g W x := by
    let T := V ((g : End n) x)
    have hh : (g : End n) * (star g : End n) = 1 := (Unitary.mul_star_self_of_mem g.property)
    change star ((star g : End n) * T * (g : End n)) * ((star g : End n) * T * (g : End n)) =
      (star g : End n) * (star T * T) * (g : End n)
    simp only [star_mul, star_star]
    simp only [mul_assoc, ← mul_assoc (g : End n) (star g : End n), hh, one_mul]
  rw [hsSq_eq_adjoint_trace, hE, rotateTensor_trace]
  exact (hsSq_eq_adjoint_trace _).symm

theorem tensorRotationHeat_hsSq (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    hsSq (tensorRotationHeat hn t V x) ≤ scalarRotationHeat hn t (fun y => hsSq (V y)) x := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let F := fun g : TensorRotationGroup n => J (rotateTensor g V x)
  have hF : Continuous F := J.continuous.comp (continuous_rotateTensor hV x)
  have hi : Integrable (fun g => ‖F g‖) μ :=
    hF.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : Integrable (fun g => ‖F g‖^2) μ :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ := weighted_square_jensen (μ := μ) (k := fun _ => 1) (f := fun g => ‖F g‖)
    (integrable_const 1) (ae_of_all _ fun _ => zero_le_one)
    (by simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul])
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hq)
  simp only [one_mul] at hJ
  have hNorm : ‖∫ g, F g ∂μ‖ ≤ ∫ g, ‖F g‖ ∂μ := norm_integral_le_integral_norm _
  have hSq : ‖∫ g, F g ∂μ‖^2 ≤ ∫ g, ‖F g‖^2 ∂μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hJ
  have hL : hsSq (tensorRotationHeat hn t V x) = ‖∫ g, F g ∂μ‖^2 := by
    change ‖J (∫ g, rotateTensor g V x ∂μ)‖^2 = _
    rw [J.integral_comp_comm (rotateTensor_integrable hn t hV x)]
  have hR : (∫ g, ‖F g‖^2 ∂μ) = scalarRotationHeat hn t (fun y => hsSq (V y)) x := by
    apply integral_congr_ae
    exact ae_of_all _ fun g => hsSq_rotateTensor g V x
  rw [hL,← hR]
  exact hSq

theorem hessS_scalarRotationHeat_hsSq (hn : 0 < n) (t : NNReal)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    hsSq (hessS (scalarRotationHeat hn t f) x) ≤
      scalarRotationHeat hn t (fun y => hsSq (hessS f y)) x := by
  rw [hessS_rotationHeat hn t hf]
  exact tensorRotationHeat_hsSq hn t (contDiff_covD (contDiff_gradS hf)).continuous x

end YauGap.Geometry
