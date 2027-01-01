module

public import Gap.Geometry.RankThreeLieAverage
public import Gap.Angular.TensorHeatTimeIdentity

/-! # Integral energy dissipation of the genuine covariant three-tensor heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 700000 in
theorem rankThreeHeat_derivative (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V x)
      (rankThreeCasimir (rankThreeRotationHeat hn (Real.toNNReal s) V) x) s := by
  let Q : ℝ → RankThree n := fun t => rankThreeRotationHeat hn (Real.toNNReal t) V x
  let D : ℝ → RankThree n := fun t =>
    rankThreeCasimir (rankThreeRotationHeat hn (Real.toNNReal t) V) x
  let i : ℝ → ℝ × Amb n := fun t => (t,x)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  let q : ℝ × Amb n → RankThree n := fun p => rankThreeRotationHeat hn (Real.toNNReal p.1) V p.2
  let d : ℝ × Amb n → RankThree n := fun p =>
    rankThreeCasimir (rankThreeRotationHeat hn (Real.toNNReal p.1) V) p.2
  have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hV
  have hd : Continuous d := rankThreeCasimir_heat_joint_continuous hn hV
  have hQ : Continuous Q := Continuous.comp (g := q) (f := i) hq hi
  have hD : Continuous D := Continuous.comp (g := d) (f := i) hd hi
  have hInt (r : ℝ) (hr : 0 ≤ r) : (∫ y in 0..r, D y) = Q r - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr hQ.continuousOn
      (fun y hy => (rankThreeHeat_derivative_right hn hV x hy.1.le).mono (fun _ hz => hz.le))
      (hD.intervalIntegrable 0 r)
  have hFT := intervalIntegral.integral_hasDerivAt_right
    (hD.intervalIntegrable 0 s) hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have he : (fun r => (∫ y in 0..r,D y) + Q 0) =ᶠ[𝓝 s] Q := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    rw [hInt r (mem_Ioi.mp hr).le,sub_add_cancel]
  exact (hFT.add_const (Q 0)).congr_of_eventuallyEq he.symm

theorem rankThreeHeat_normSq_derivative_right (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {s : ℝ} (hs : 0 ≤ s) :
    let Q := fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V
    HasDerivWithinAt (fun t => ‖Q t x‖^2) (2 * ⟪rankThreeCasimir (Q s) x,Q s x⟫_ℝ) (Ici s) s := by
  dsimp only
  let Q := fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V
  have h := rankThreeHeat_derivative_right hn hV x hs
  have hd := h.inner ℝ h
  simp only [real_inner_self_eq_norm_sq] at hd
  refine hd.congr_deriv ?_
  change ⟪Q s x,rankThreeCasimir (Q s) x⟫_ℝ + ⟪rankThreeCasimir (Q s) x,Q s x⟫_ℝ = _
  rw [real_inner_comm (Q s x)]
  ring

theorem integrable_rankThreeHeat_roundTime {t : ℝ} {f : Amb n × ℝ → ℝ}
    (hf : Continuous f) : Integrable f ((round n).prod (volume.restrict (Ioc 0 t))) := by
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩))
  have hi := hf.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi

set_option maxHeartbeats 500000 in
theorem rankThreeHeat_energy_dissipation (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun s : ℝ => rankThreeRotationHeat hn (Real.toNNReal s) V
    (∫ x, ‖V x‖^2 ∂round n) - (∫ x, ‖Q t x‖^2 ∂round n) =
      2 * (∫ s in 0..t, ∫ x, rankThreeLieEnergy (Q s) x ∂round n) := by
  dsimp only
  let Q : ℝ → Amb n → RankThree n := fun s => rankThreeRotationHeat hn (Real.toNNReal s) V
  let f : Amb n × ℝ → ℝ := fun p => 2*⟪rankThreeCasimir (Q p.2) p.1,Q p.2 p.1⟫_ℝ
  have hQ : Continuous (fun p : ℝ × Amb n => Q p.1 p.2) := rankThreeRotationHeat_joint_continuous hn hV
  have hD : Continuous (fun p : ℝ × Amb n => rankThreeCasimir (Q p.1) p.2) :=
    rankThreeCasimir_heat_joint_continuous hn hV
  have hf : Continuous f := ((hD.inner hQ).comp continuous_swap).const_mul 2
  have hI := integrable_rankThreeHeat_roundTime (t := t) hf
  have hEq (x : Amb n) : ‖Q t x‖^2 - ‖V x‖^2 = ∫ r in 0..t, f (x,r) := by
    let i : ℝ → ℝ × Amb n := fun r => (r,x)
    let j : ℝ → Amb n × ℝ := fun r => (x,r)
    have hi : Continuous i := continuous_id.prodMk continuous_const
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hA : Continuous (fun r : ℝ => ‖Q r x‖^2) := (hQ.comp hi).norm.pow 2
    have hB : Continuous (fun r : ℝ => f (x,r)) := hf.comp hj
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hA.continuousOn
      (fun r hr => (rankThreeHeat_normSq_derivative_right hn hV x hr.1.le).mono (fun _ hz => hz.le))
      (hB.intervalIntegrable 0 t)
    have hZero : Q 0 = V := by simp only [Q,Real.toNNReal_zero,rankThreeRotationHeat_zero]
    rw [hZero] at hFTC
    exact hFTC.symm
  have hVn : Integrable (fun x => ‖V x‖^2) (round n) :=
    round_integrable_of_continuous (hV.continuous.norm.pow 2)
  have hQn : Integrable (fun x => ‖Q t x‖^2) (round n) :=
    round_integrable_of_continuous ((rankThreeRotationHeat_contDiff hn _ hV).continuous.norm.pow 2)
  have hFTC : (∫ x, ‖Q t x‖^2 ∂round n) - (∫ x, ‖V x‖^2 ∂round n) =
      ∫ r in 0..t, ∫ x, f (x,r) ∂round n := by
    rw [← integral_sub hQn hVn,integral_congr_ae (ae_of_all _ hEq)]
    simp only [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hI
  have hP (r : ℝ) : (∫ x, f (x,r) ∂round n) =
      -(2 * ∫ x, rankThreeLieEnergy (Q r) x ∂round n) := by
    unfold f
    rw [integral_const_mul]
    change 2 * roundRankThreePair n (rankThreeCasimir (Q r)) (Q r) = _
    rw [round_rankThree_casimir_energy hn (rankThreeRotationHeat_contDiff hn _ hV),mul_neg]
  simp_rw [hP,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hFTC
  linarith only [hFTC]

end YauGap.Geometry
