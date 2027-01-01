module

public import Gap.Recovery.VectorHeatEnergy

/-! # Integrated one-form heat and its scale-uniform gradient gain -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem roundVectorPair_heat_commutes_D (hn : 0 < n) (t : NNReal)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : ContDiff ℝ ∞ Z) :
    roundVectorPair n Y (vectorHeatD (vectorRotationHeat hn t Z)) =
      roundVectorPair n Y (vectorRotationHeat hn t (vectorHeatD Z)) := by
  let Q := fun r F => vectorRotationHeat hn (Real.toNNReal r) F
  let W := vectorRotationHeat hn t Z
  let U := vectorRotationHeat hn t Y
  have hW := vectorRotationHeat_contDiff hn t hZ
  have hU := vectorRotationHeat_continuous hn t hY
  have h₁ := roundVectorPair_heat_derivative_within hn hY hW (t := 0) le_rfl
  have h₂ := roundVectorPair_heat_derivative_within hn hU hZ (t := 0) le_rfl
  change HasDerivWithinAt (fun r => roundVectorPair n Y (Q r W))
    (-roundVectorPair n Y (vectorHeatD (Q 0 W))) (Ici 0) 0 at h₁
  change HasDerivWithinAt (fun r => roundVectorPair n U (Q r Z))
    (-roundVectorPair n U (vectorHeatD (Q 0 Z))) (Ici 0) 0 at h₂
  have hQ0 (F : Amb n → Amb n) : Q 0 F = F := by simp [Q]
  rw [hQ0] at h₁ h₂
  have he (r : ℝ) : roundVectorPair n Y (Q r W) = roundVectorPair n U (Q r Z) := by
    have hs : Q r W = vectorRotationHeat hn t (Q r Z) := by
      funext x
      change vectorRotationHeat hn (Real.toNNReal r) (vectorRotationHeat hn t Z) x =
        vectorRotationHeat hn t (vectorRotationHeat hn (Real.toNNReal r) Z) x
      rw [← vectorRotationHeat_semigroup hn t (Real.toNNReal r) hZ.continuous,
        ← vectorRotationHeat_semigroup hn (Real.toNNReal r) t hZ.continuous,add_comm]
    rw [hs,roundVectorPair_heat_selfAdjoint hn t hY (vectorRotationHeat_continuous hn _ hZ.continuous)]
  rw [funext he] at h₁
  have hh := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₁ h₂
  rw [← roundVectorPair_heat_selfAdjoint hn t hY (vectorHeatD_contDiff hZ).continuous] at hh
  exact neg_inj.mp hh

private theorem vector_heatD_pair_nonneg (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0) :
    0 ≤ roundVectorPair n Y (vectorHeatD Y) := by
  rw [roundVectorPair_comm,roundVectorPair_heatD_energy hn hY hY hTan hTan]
  unfold roundVectorPair
  simp only [real_inner_self_eq_norm_sq]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- Integrated squared heat evolution of a true one-form source generated
by a smooth tangent field. -/
theorem round_vector_heatD_integral (hn : 0 < n) {F : Amb n → Amb n}
    (hF : ContDiff ℝ ∞ F) (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪F x,x⟫_ℝ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let Z := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) (vectorHeatD F)
    2*(∫ r in 0..t, roundVectorPair n (Z r) (Z r)) ≤ roundVectorPair n F (vectorHeatD F) := by
  let Q := fun r W => vectorRotationHeat hn (Real.toNNReal r) W
  let D := vectorHeatD F
  let Z := fun r : ℝ => Q r D
  let e := fun r : ℝ => roundVectorPair n F (Q (2*r) D)
  have hD : ContDiff ℝ ∞ D := vectorHeatD_contDiff hF
  have hDT (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪D x,x⟫_ℝ = 0 :=
    vectorHeatD_tangent hn hF hTan hx
  have he : Continuous e := (roundVectorPair_heat_continuous hn hF.continuous hD.continuous).comp
    (continuous_const.mul continuous_id)
  have hZ : Continuous (fun r : ℝ => roundVectorPair n (Z r) (Z r)) := by
    let z := fun p : ℝ × Amb n => Z p.1 p.2
    have hz : Continuous z := vectorRotationHeat_joint_continuous hn hD.continuous
    exact (Smoothing.round_param n).continuous_integral (f := fun r x => ⟪z (r,x),z (r,x)⟫_ℝ) (hz.inner hz)
  have hQ (r : ℝ) (hr : 0 ≤ r) (W : Amb n → Amb n) (hW : Continuous W) :
      Q (2*r) W = Q r (Q r W) := by
    funext x
    change vectorRotationHeat hn (Real.toNNReal (2*r)) W x =
      vectorRotationHeat hn (Real.toNNReal r) (vectorRotationHeat hn (Real.toNNReal r) W) x
    rw [two_mul,Real.toNNReal_add hr hr,vectorRotationHeat_semigroup hn _ _ hW]
  have he' (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt e (-2*roundVectorPair n (Z r) (Z r)) r := by
    have hW := vectorRotationHeat_contDiff hn (Real.toNNReal (2*r)) hD
    have hWT (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
        ⟪Q (2*r) D x,x⟫_ℝ = 0 := vectorRotationHeat_tangent hn _ hD.continuous hDT hx
    have hh := roundVectorPair_heat_derivative hn hF.continuous hD
      (mul_pos (by norm_num : 0 < (2 : ℝ)) hr.1)
    have h₂ : HasDerivAt (fun r : ℝ => 2*r) 2 r := by
      simpa using (hasDerivAt_id' r).const_mul (2 : ℝ)
    have hDer := hh.comp r h₂
    have hE : roundVectorPair n F (vectorHeatD (Q (2*r) D)) =
        roundVectorPair n (Z r) (Z r) := by
      rw [← roundVectorPair_heatD_selfAdjoint hn hF hW hTan hWT]
      change roundVectorPair n D (Q (2*r) D) = _
      rw [hQ r hr.1.le D hD.continuous]
      exact roundVectorPair_heat_selfAdjoint hn _ hD.continuous (vectorRotationHeat_continuous hn _ hD.continuous)
    have heD : HasDerivAt e (-roundVectorPair n F (vectorHeatD (Q (2*r) D))*2) r := hDer
    exact heD.congr_deriv (by rw [← hE]; ring)
  have hEt : 0 ≤ e t := by
    let W := Q t F
    have hW := vectorRotationHeat_contDiff hn (Real.toNNReal t) hF
    have hu (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪W x,x⟫_ℝ = 0 :=
      vectorRotationHeat_tangent hn _ hF.continuous hTan hx
    have h₁ : e t = roundVectorPair n W (Q t D) := by
      unfold e
      rw [hQ t ht D hD.continuous]
      exact roundVectorPair_heat_selfAdjoint hn _ hF.continuous (vectorRotationHeat_continuous hn _ hD.continuous)
    rw [h₁,← roundVectorPair_heat_commutes_D hn _ hW.continuous hF]
    exact vector_heatD_pair_nonneg hn hW hu
  have hEt₀ : e 0 = roundVectorPair n F D := by simp [e,Q]
  have hx (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt e (-2*roundVectorPair n (Z r) (Z r)) (Ioi r) r :=
    (he' r hr).hasDerivWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht he.continuousOn hx
    ((hZ.const_mul (-2)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul,hEt₀] at hI
  change 2*(∫ r in 0..t, roundVectorPair n (Z r) (Z r)) ≤ roundVectorPair n F D
  linarith only [hI,hEt]

end YauGap.Recovery
