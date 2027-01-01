module

public import Gap.Recovery.VectorHeatAdjoint
public import Gap.Recovery.VectorGreen
public import Gap.Core.Smoothing.Parameters

/-! # Weak evolution and Dirichlet energy for the genuine one-form heat -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

def vectorHeatD (Y : Amb n → Amb n) : Amb n → Amb n := fun x => -vectorCasimirField Y x

theorem vectorHeatD_contDiff {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (vectorHeatD Y) := by
  unfold vectorHeatD vectorCasimirField
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    vectorLieDerivative_contDiff _ (vectorLieDerivative_contDiff _ hY)).const_smul _).neg

theorem vectorHeatD_tangent (hn : 0 < n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪vectorHeatD Y x,x⟫_ℝ = 0 := by
  rw [vectorHeatD,vectorCasimirField_eq_rough hn hY hYtan hx,inner_neg_left,inner_sub_left,hYtan x hx]
  simp [roughLapVector,covDTensor,sum_inner,proj_tangent hn hx]

/-- The one-form Casimir controls the full covariant first derivative, and
includes exactly the Ricci-one shift on the scaled sphere. -/
theorem roundVectorPair_heatD_energy (hn : 0 < n) {Y Z : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    (hZtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Z x,x⟫_ℝ = 0) :
    roundVectorPair n (vectorHeatD Y) Z =
      (∫ x, ⟪Geometry.tensorCoordinates (covD Y x),Geometry.tensorCoordinates (covD Z x)⟫_ℝ ∂round n) +
        roundVectorPair n Y Z := by
  let T := fun x => (covD Y x).adjoint
  let J := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv
  have hT : ContDiff ℝ ∞ T := J.contDiff.comp (contDiff_covD hY)
  have hVol := isotropic_round_stress hn
  have hi : Integrable (fun x => ⟪Y x,Z x⟫_ℝ) (round n) := hVol.integrable (hY.continuous.inner hZ.continuous)
  have hR : Integrable (fun x => ⟪roughLapVector Y x,Z x⟫_ℝ) (round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have h := ContDiff.sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      ((covDTensor_contDiff (Y := fun _ => e i) (contDiff_covD hY) contDiff_const).clm_apply contDiff_const :
        ContDiff ℝ ∞ (fun x => covDTensor (covD Y) x (e i) (e i))))
    exact hVol.integrable (h.continuous.inner hZ.continuous)
  unfold roundVectorPair
  have he : (fun x => ⟪vectorHeatD Y x,Z x⟫_ℝ) =ᵐ[round n]
      (fun x => ⟪Y x,Z x⟫_ℝ - ⟪roughLapVector Y x,Z x⟫_ℝ) := by
    filter_upwards [round_support n] with x hx
    rw [vectorHeatD,vectorCasimirField_eq_rough hn hY hYtan hx,neg_sub,inner_sub_left]
  rw [integral_congr_ae he,integral_sub hi hR,round_rough_vector_green hn hY hZ hZtan,sub_neg_eq_add,add_comm]

theorem roundVectorPair_heatD_selfAdjoint (hn : 0 < n) {Y Z : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    (hZtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Z x,x⟫_ℝ = 0) :
    roundVectorPair n (vectorHeatD Y) Z = roundVectorPair n Y (vectorHeatD Z) := by
  rw [roundVectorPair_comm Y (vectorHeatD Z),roundVectorPair_heatD_energy hn hY hZ hYtan hZtan,
    roundVectorPair_heatD_energy hn hZ hY hZtan hYtan,roundVectorPair_comm Z Y]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => real_inner_comm _ _

theorem joint_integrable_round_time {t : ℝ} {G : Type*} [NormedAddCommGroup G]
    {f : Amb n × ℝ → G}
    (hf : Continuous f) : Integrable f ((round n).prod (volume.restrict (Ioc 0 t))) := by
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩)
  have hi := hf.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi

theorem roundVectorPair_heat_continuous (hn : 0 < n)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : Continuous Z) :
    Continuous (fun t : ℝ => roundVectorPair n Y (vectorRotationHeat hn (Real.toNNReal t) Z)) := by
  let f := fun (t : ℝ) (x : Amb n) => ⟪Y x,vectorRotationHeat hn (Real.toNNReal t) Z x⟫_ℝ
  have h : Continuous (Function.uncurry f) := (hY.comp continuous_snd).inner
    (vectorRotationHeat_joint_continuous hn hZ)
  exact (Smoothing.round_param n).continuous_integral h

private theorem roundVectorPair_heatD_continuous (hn : 0 < n)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : ContDiff ℝ ∞ Z) :
    Continuous (fun t : ℝ => roundVectorPair n Y (vectorHeatD (vectorRotationHeat hn (Real.toNNReal t) Z))) := by
  let f := fun (t : ℝ) (x : Amb n) => ⟪Y x,vectorHeatD (vectorRotationHeat hn (Real.toNNReal t) Z) x⟫_ℝ
  have h : Continuous (Function.uncurry f) := (hY.comp continuous_snd).inner
    (vectorCasimirField_heat_joint_continuous hn hZ).neg
  exact (Smoothing.round_param n).continuous_integral h

private theorem pointwise_vectorHeat_primitive (hn : 0 < n) {Z : Amb n → Amb n}
    (hZ : ContDiff ℝ ∞ Z) (x v : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
    (∫ s in 0..t, ⟪v,vectorCasimirField (Q s) x⟫_ℝ) =
      ⟪v,Q t x⟫_ℝ - ⟪v,Q 0 x⟫_ℝ := by
  let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
  let L := innerSL ℝ v
  have hQ : Continuous (fun s => Q s x) := tensorHeatLaw_integral_continuous hn
    (continuous_rotateVector hZ.continuous x)
  have hF := L.continuous.comp hQ
  have hD := L.continuous.comp (vectorCasimirField_heat_time_continuous hn hZ x)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF.continuousOn
    (fun s hs => (round_vector_heat_derivative_right hn hZ x v hs.1.le).mono (fun _ hz => hz.le))
    (hD.intervalIntegrable 0 t)

set_option maxHeartbeats 700000 in
private theorem roundVectorPair_heat_primitive (hn : 0 < n)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : ContDiff ℝ ∞ Z) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
    (∫ s in 0..t,-roundVectorPair n Y (vectorHeatD (Q s))) =
      roundVectorPair n Y (Q t)-roundVectorPair n Y (Q 0) := by
  let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
  let d := fun p : Amb n × ℝ => ⟪Y p.1,vectorCasimirField (Q p.2) p.1⟫_ℝ
  let c := fun p : ℝ × Amb n => vectorCasimirField (Q p.1) p.2
  have hc : Continuous c := vectorCasimirField_heat_joint_continuous hn hZ
  have hcs : Continuous (c ∘ (Prod.swap : (Amb n × ℝ) → ℝ × Amb n)) := hc.comp continuous_swap
  have hd : Continuous d := (hY.comp continuous_fst).inner hcs
  have hi (s : ℝ) : Integrable (fun x => ⟪Y x,Q s x⟫_ℝ) (round n) :=
    (isotropic_round_stress hn).integrable (hY.inner (vectorRotationHeat_continuous hn _ hZ.continuous))
  have hD' (s : ℝ) : -roundVectorPair n Y (vectorHeatD (Q s)) = ∫ x, d (x,s) ∂round n := by
    simp only [roundVectorPair,vectorHeatD,inner_neg_right,integral_neg,neg_neg,d]
  change (∫ s in 0..t,-roundVectorPair n Y (vectorHeatD (Q s))) = _
  simp only [hD',intervalIntegral.integral_of_le ht]
  rw [← integral_integral_swap (joint_integrable_round_time (t := t) hd)]
  change _ = (∫ x, ⟪Y x,Q t x⟫_ℝ ∂round n) - ∫ x, ⟪Y x,Q 0 x⟫_ℝ ∂round n
  rw [← integral_sub (hi t) (hi 0)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simpa only [intervalIntegral.integral_of_le ht] using pointwise_vectorHeat_primitive hn hZ x (Y x) ht

/-- Weak derivative of the real rotation heat, including the initial time. -/
theorem roundVectorPair_heat_derivative_within (hn : 0 < n)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : ContDiff ℝ ∞ Z) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
    HasDerivWithinAt (fun r : ℝ => roundVectorPair n Y (Q r))
      (-roundVectorPair n Y (vectorHeatD (Q t))) (Ici 0) t := by
  let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
  let F := fun r : ℝ => roundVectorPair n Y (Q r)
  let D := fun r : ℝ => -roundVectorPair n Y (vectorHeatD (Q r))
  have hD : Continuous D := (roundVectorPair_heatD_continuous hn hY hZ).neg
  have hInt := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have hN : EqOn (fun r => (∫ s in 0..r,D s)+F 0) F (Ici 0) := by
    intro r hr
    have he : (∫ s in 0..r,D s) = F r-F 0 := roundVectorPair_heat_primitive hn hY hZ hr
    change (∫ s in 0..r,D s)+F 0 = F r

    rw [he,sub_add_cancel]
  exact (hInt.add_const _).hasDerivWithinAt.congr hN.symm (hN ht).symm

theorem roundVectorPair_heat_derivative (hn : 0 < n)
    {Y Z : Amb n → Amb n} (hY : Continuous Y) (hZ : ContDiff ℝ ∞ Z) {t : ℝ} (ht : 0 < t) :
    let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) Z
    HasDerivAt (fun r : ℝ => roundVectorPair n Y (Q r))
      (-roundVectorPair n Y (vectorHeatD (Q t))) t :=
  (roundVectorPair_heat_derivative_within hn hY hZ ht.le).hasDerivAt (Ici_mem_nhds ht)

end YauGap.Recovery
