module

public import Gap.Recovery.VectorHeatDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

/-- Uniform integrated heat smoothing in the actual one-form first energy
norm, tested through the physical weak representation of the output. -/
theorem actual_vector_heat_time_dual (hn : 0 < n) {F : Amb n → Amb n}
    (hF : ContDiff ℝ ∞ F) (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪F x,x⟫_ℝ = 0)
    {t : ℝ} (ht : 0 ≤ t) (Y : ℝ → Amb n → Amb n) (hY : Continuous (Function.uncurry Y))
    (hSource : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      roundVectorPair n F W = ∫ r in 0..t, roundVectorPair n (Y r) (vectorRotationHeat hn (Real.toNNReal r) W)) :
    (∫ x,‖F x‖^2+hsSq (covD F x) ∂round n) ≤
      (1/2)*(∫ r in 0..t,∫ x,‖Y r x‖^2 ∂round n) := by
  let D := vectorHeatD F
  let Z := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) D
  have hD : ContDiff ℝ ∞ D := vectorHeatD_contDiff hF
  have hZ : Continuous (Function.uncurry Z) := vectorRotationHeat_joint_continuous hn hD.continuous
  have hYZ : Continuous (fun r : ℝ => roundVectorPair n (Y r) (Z r)) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => ⟪Y r x,Z r x⟫_ℝ) (hY.inner hZ)
  have hYY : Continuous (fun r : ℝ => ∫ x,‖Y r x‖^2 ∂round n) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => ‖Y r x‖^2) (hY.norm.pow 2)
  have hZZ : Continuous (fun r : ℝ => ∫ x,‖Z r x‖^2 ∂round n) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => ‖Z r x‖^2) (hZ.norm.pow 2)
  have hPoint (r : ℝ) : roundVectorPair n (Y r) (Z r) ≤
      (1/4)*(∫ x,‖Y r x‖^2 ∂round n)+(∫ x,‖Z r x‖^2 ∂round n) := by
    have hYS : Continuous (Y r) := hY.comp (continuous_const.prodMk continuous_id)
    have hZS : Continuous (Z r) := vectorRotationHeat_continuous hn _ hD.continuous
    have hVol := isotropic_round_stress hn
    have hi : Integrable (fun x => ⟪Y r x,Z r x⟫_ℝ) (round n) := hVol.integrable (hYS.inner hZS)
    have hj : Integrable (fun x => (1/4)*‖Y r x‖^2) (round n) :=
      (hVol.integrable (hYS.norm.pow 2)).const_mul (1/4)
    have hk : Integrable (fun x => ‖Z r x‖^2) (round n) := hVol.integrable (hZS.norm.pow 2)
    rw [← integral_const_mul,← integral_add hj hk]
    apply integral_mono hi (hj.add hk)
    intro x
    have h := real_inner_le_norm (Y r x) (Z r x)
    have hu := sq_nonneg (‖Y r x‖-2*‖Z r x‖)
    change ⟪Y r x,Z r x⟫_ℝ ≤ (1/4)*‖Y r x‖^2+‖Z r x‖^2
    nlinarith only [h,hu]
  have hh := intervalIntegral.integral_mono_on (μ := volume) ht (hYZ.intervalIntegrable 0 t)
    (((hYY.const_mul (1/4)).add hZZ).intervalIntegrable 0 t) (fun r _ => hPoint r)
  change (∫ r in 0..t, roundVectorPair n (Y r) (Z r)) ≤
    ∫ r in 0..t, (1/4)*(∫ x, ‖Y r x‖^2 ∂round n)+(∫ x,‖Z r x‖^2 ∂round n) at hh
  rw [intervalIntegral.integral_add ((hYY.const_mul (1/4)).intervalIntegrable 0 t) (hZZ.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at hh
  have hS : roundVectorPair n F D = ∫ r in 0..t, roundVectorPair n (Y r) (Z r) := hSource D hD
  rw [← hS] at hh
  have hE := round_vector_heatD_integral hn hF hTan ht
  change 2*(∫ r in 0..t, roundVectorPair n (Z r) (Z r)) ≤ roundVectorPair n F D at hE
  simp only [roundVectorPair,real_inner_self_eq_norm_sq] at hE
  have hFenergy : roundVectorPair n F D = ∫ x, ‖F x‖^2+hsSq (covD F x) ∂round n := by
    rw [roundVectorPair_comm,roundVectorPair_heatD_energy hn hF hF hTan hTan,roundVectorPair]
    simp only [real_inner_self_eq_norm_sq,hsSq]
    let L : End n →ₗ[ℝ] TensorCoordinates n := Geometry.tensorCoordinates
    have hL := LinearMap.continuous_of_finiteDimensional L
    have hVol := isotropic_round_stress hn
    have hi : Integrable (fun x => ‖F x‖^2) (round n) :=
      hVol.integrable (hF.continuous.norm.pow 2)
    have hj : Integrable (fun x => ‖Geometry.tensorCoordinates (covD F x)‖^2) (round n) :=
      hVol.integrable ((hL.comp (contDiff_covD hF).continuous).norm.pow 2)
    rw [integral_add hi hj,add_comm]
  rw [← hFenergy]
  have hAbs : 2*(∫ r in 0..t,∫ x,‖Z r x‖^2 ∂round n) ≤ roundVectorPair n F D := hE
  linarith only [hh,hAbs]

end YauGap.Recovery
