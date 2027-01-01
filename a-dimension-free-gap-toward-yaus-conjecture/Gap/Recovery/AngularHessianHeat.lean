module

public import Gap.Recovery.HessianCurl
public import Gap.Recovery.AngularCorrectedDivergence
public import Gap.Angular.TensorHeatJointEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem roundTensorHalfCurlSq_add_le {U V : Amb n → End n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    roundTensorHalfCurlSq (U+V) x ≤ 2*(roundTensorHalfCurlSq U x+roundTensorHalfCurlSq V x) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let X := fun T i j k => columnCurl (fun a b c => ⟪e a,covDTensor T x (e b) (e c)⟫_ℝ) i j k
  have hA (i j k : Fin (n+2)) : X (U+V) i j k = X U i j k + X V i j k := by
    simp only [X,columnCurl,covDTensor_add_field hU hV]
    change ⟪e i,covDTensor U x (e j) (e k)+covDTensor V x (e j) (e k)⟫_ℝ -
      ⟪e j,covDTensor U x (e i) (e k)+covDTensor V x (e i) (e k)⟫_ℝ = _
    rw [inner_add_right,inner_add_right]
    ring
  let a := fun T k => ∑ i,∑ j,(1/2 : ℝ)*(X T i j k)^2
  have he (T : Amb n → End n) : roundTensorHalfCurlSq T x = ∑ k,a T k := by
    simp only [a,X,roundTensorHalfCurlSq,Finset.mul_sum]
    rfl
  rw [he,he,he,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  unfold a
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [hA]
  nlinarith only [sq_nonneg (X U i j k-X V i j k)]

/-- The integrated Hessian curl in the angular argument is controlled by
the true one-form dual norm of its gradient. -/
theorem round_heat_hessS_halfCurlSq_dual (hn : 0 < n) {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u)
    {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hDual : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n (gradS u) W)^2 ≤ D*(∫ x,t⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n)) :
    (∫ r in 0..t,∫ x,roundTensorHalfCurlSq (tensorRotationHeat hn (Real.toNNReal r) (hessS u)) x ∂round n) ≤
      6*D := by
  let Z := fun r : ℝ => tensorRotationHeat hn (Real.toNNReal r) (hessS u)
  let Y := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) (gradS u)
  have hZ : Continuous (fun p : ℝ × Amb n => roundTensorHalfCurlSq (Z p.1) p.2) :=
    tensorRotationHeat_halfCurl_joint_continuous hn (contDiff_covD (contDiff_gradS hu))
  have hY : Continuous (Function.uncurry Y) := vectorRotationHeat_joint_continuous hn (contDiff_gradS hu).continuous
  have hA : Continuous (fun r : ℝ => ∫ x, roundTensorHalfCurlSq (Z r) x ∂round n) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => roundTensorHalfCurlSq (Z r) x) hZ
  have hB : Continuous (fun r : ℝ => ∫ x, ‖Y r x‖^2 ∂round n) :=
    (Smoothing.round_param n).continuous_integral (f := fun r x => ‖Y r x‖^2) (hY.norm.pow 2)
  have hPt (r : ℝ) : (∫ x, roundTensorHalfCurlSq (Z r) x ∂round n) ≤
      4*(∫ x, ‖Y r x‖^2 ∂round n) := by
    let w := scalarRotationHeat hn (Real.toNNReal r) u
    have hw : ContDiff ℝ ∞ w := scalarRotationHeat_contDiff hn _ hu
    have hZ' : Z r = hessS w := (funext (hessS_rotationHeat hn _ hu)).symm
    have hY' : Y r = gradS w := (funext (gradS_rotationHeat hn _ hu)).symm
    rw [hZ',hY',← integral_const_mul]
    have hVol := isotropic_round_stress hn
    have hi : Integrable (roundTensorHalfCurlSq (hessS w)) (round n) :=
      hVol.integrable (continuous_roundTensorHalfCurlSq (contDiff_covD (contDiff_gradS hw)))
    have hj : Integrable (fun x => 4*‖gradS w x‖^2) (round n) :=
      (hVol.integrable ((contDiff_gradS hw).continuous.norm.pow 2)).const_mul 4
    exact integral_mono_ae hi hj ((round_support n).mono fun x hx => round_hessS_halfCurlSq_le hn hw hx)
  have hI := intervalIntegral.integral_mono_on (μ := volume) ht.le (hA.intervalIntegrable 0 t)
    ((hB.const_mul 4).intervalIntegrable 0 t) (fun r _ => hPt r)
  change (∫ r in 0..t,∫ x,roundTensorHalfCurlSq (Z r) x ∂round n) ≤
    ∫ r in 0..t,4*(∫ x,‖Y r x‖^2 ∂round n) at hI
  rw [intervalIntegral.integral_const_mul] at hI
  have hDual' := actual_vector_integrated_heat_dual hn ht hD (contDiff_gradS hu)
    (fun _ hx => proj_tangent hn hx _) hDual
  exact hI.trans ((mul_le_mul_of_nonneg_left hDual' (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

end YauGap.Recovery
