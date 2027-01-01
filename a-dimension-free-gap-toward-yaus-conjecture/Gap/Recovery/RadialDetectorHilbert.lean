module

public import Gap.Recovery.RadialDetector
public import Gap.Angular.LocalWedgeEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

theorem radialDetector_fderiv_symmetric {a : ℝ} (ha : 0 < a) (w u v : Amb n) :
    ⟪fderiv ℝ (radialDetector a) w u,v⟫_ℝ = ⟪u,fderiv ℝ (radialDetector a) w v⟫_ℝ := by
  by_cases hw : w = 0
  · simp [hw,radialDetector_derivative_at_zero ha]
  · rw [radialDetector_fderiv_nonzero a hw]
    let z : Amb n := ‖w‖⁻¹ • w
    let c := stoppedLength a ‖w‖/‖w‖
    let d := stopDerivative a ‖w‖-c
    change ⟪c • u+d • (⟪z,u⟫_ℝ • z),v⟫_ℝ = ⟪u,c • v+d • (⟪z,v⟫_ℝ • z)⟫_ℝ
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm u z]
    ring

theorem radialDetector_trace_pair {a : ℝ} (ha : 0 < a) (w : Amb n) (Z : End n) :
    ⟪Geometry.tensorCoordinates Z,Geometry.tensorCoordinates (fderiv ℝ (radialDetector a) w)⟫_ℝ =
      LinearMap.trace ℝ (Amb n) ((fderiv ℝ (radialDetector a) w).comp Z).toLinearMap := by
  rw [tensor_inner_eq_trace _ _ (radialDetector_fderiv_symmetric ha w)]

/-- Only fixed-input Hilbert boundedness is used to pass through the
nonlinear covariant derivative in the weak detector. -/
theorem radialDetector_fderiv_hilbert_bound {a : ℝ} (ha : 0 < a) (w : Amb n) :
    ‖Geometry.tensorCoordinates (fderiv ℝ (radialDetector a) w)‖ ≤
      ‖Geometry.tensorCoordinates (ContinuousLinearMap.id ℝ (Amb n))‖+1 := by
  by_cases hw : w = 0
  · simp only [hw,radialDetector_derivative_at_zero ha]
    exact le_add_of_nonneg_right zero_le_one
  rw [radialDetector_fderiv_nonzero a hw]
  let D := ContinuousLinearMap.id ℝ (Amb n)
  let u : Amb n := ‖w‖⁻¹ • w
  let α := stoppedLength a ‖w‖/‖w‖
  let b := stopDerivative a ‖w‖
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hw₀.ne']
  have hα : 0 ≤ α ∧ α ≤ 1 :=
    ⟨div_nonneg (stoppedLength_nonneg_le hw₀.le).1 hw₀.le,
      (div_le_one hw₀).2 (stoppedLength_nonneg_le hw₀.le).2⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨stopDerivative_nonneg a ‖w‖,stopDerivative_le_one a ‖w‖⟩
  have huC : ‖Geometry.tensorCoordinates (rankOne ℝ u u)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [hsSq,one_pow] using hsSq_rankOne_unit u hu)
  have hab : |b-α| ≤ 1 := abs_le.2 ⟨by linarith only [hb.1,hα.2],by linarith only [hb.2,hα.1]⟩
  change ‖Geometry.tensorCoordinates (α • D+(b-α) • rankOne ℝ u u)‖ ≤ _
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hα.1,Real.norm_eq_abs,huC,mul_one]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hα.2) hab

end YauGap.Recovery
