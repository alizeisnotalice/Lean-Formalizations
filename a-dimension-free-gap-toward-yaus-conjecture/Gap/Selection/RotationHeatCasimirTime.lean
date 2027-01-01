module

public import Gap.Geometry.TensorHeatPDE
public import Gap.Geometry.TensorHeatJointContinuity
public import Gap.Geometry.TensorPairing

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

private theorem tensor_probe_casimir (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u v : Amb n) :
    let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F 1 =
      ⟪u,tensorCasimirField V x v⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let H := fun i j => tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x
  have he (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv (F ∘ rotationPath e p (1 : TensorRotationGroup n))) 0 = L (H p.1 p.2) := by
    unfold rotationPath
    simp only [mul_one]
    exact coordinateRotation_tensorProbe_deriv2 (e p.1) (e p.2) x u v hV
  change rotationLaplacian e n F (1 : TensorRotationGroup n) = _
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hSum : (∑ i, ∑ j, L (H i j)) = L (∑ i, ∑ j, H i j) := by simp only [map_sum]
  change (1/(2*(n : ℝ))) * (∑ i, ∑ j, L (H i j)) = _
  rw [hSum,← smul_eq_mul,← map_smul]
  rfl

private theorem tensor_probe_heat_derivative_zero (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u v : Amb n) :
    HasDerivWithinAt (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,tensorCasimirField V x v⟫_ℝ (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let f := fun T : End n => L (T.adjoint * V (T x) * T)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  have hS : ContDiff ℝ ∞ (fun T : End n => T.adjoint * V (T x) * T) :=
    (rotationTensor_contDiff_param hV).comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 2 f := (L.contDiff.comp hS).of_le (by simp)
  have h := rotationHeat_derivative_smooth_probe_at_zero hn hf
  change HasDerivWithinAt (fun t => ∫ g,F g ∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n F 1) (Ici 0) 0 at h
  rw [tensor_probe_casimir hn hV x u v] at h
  have hEq : (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) =
      fun t => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t) := by
    funext t
    exact (L.integral_comp_comm (rotateTensor_integrable hn _ hV.continuous x)).symm
  rwa [hEq]

theorem tensor_probe_heat_derivative_right (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x u v : Amb n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,tensorCasimirField (tensorRotationHeat hn (Real.toNNReal s) V) x v⟫_ℝ (Ici s) s := by
  let W := tensorRotationHeat hn (Real.toNNReal s) V
  have hD := tensor_probe_heat_derivative_zero hn (tensorRotationHeat_contDiff hn (Real.toNNReal s) hV) x u v
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap : MapsTo (fun t => t-s) (Ici s) (Ici 0) := fun t ht => sub_nonneg.mpr ht
  have hC := hD.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero,one_smul] at hC
  have he : EqOn
      ((fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) W x v⟫_ℝ) ∘ (fun t => t-s))
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) (Ici s) := by
    intro t ht
    have ht' : 0 ≤ t-s := sub_nonneg.mpr ht
    have h := tensorRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hV.continuous x
    rw [← Real.toNNReal_add hs ht',show s+(t-s)=t by ring] at h
    change ⟪u,tensorRotationHeat hn (Real.toNNReal (t-s)) W x v⟫_ℝ =
      ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ
    rw [h]
  exact hC.congr he.symm (he self_mem_Ici).symm


theorem tensor_heat_casimir_primitive (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {s : ℝ} (hs : 0 ≤ s) (x : Amb n) :
    let W := fun r => tensorRotationHeat hn (Real.toNNReal r) V
    (∫ r in 0..s, tensorCasimirField (W r) x) = W s x - V x := by
  let W := fun r => tensorRotationHeat hn (Real.toNNReal r) V
  let G := fun r => tensorCasimirField (W r) x
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  have hF : Continuous (fun r => W r x) :=
    (tensorRotationHeat_joint_continuous hn hV.continuous).comp (continuous_id.prodMk continuous_const)
  have hG : Continuous G := tensorCasimirField_heat_time_continuous hn hV x
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    (L.continuous.comp hF).continuousOn
    (fun r hr => (tensor_probe_heat_derivative_right hn hV x u v hr.1.le).mono (fun _ hz => hz.le))
    ((L.continuous.comp hG).intervalIntegrable 0 s)
  change L (∫ r in 0..s,G r) = L (W s x - V x)
  rw [← L.intervalIntegral_comp_comm (hG.intervalIntegrable 0 s),map_sub]
  change (∫ y in 0..s,L (G y)) = L (W s x)-L (W 0 x) at h
  simpa only [W,Real.toNNReal_zero,tensorRotationHeat_zero] using h

theorem tensor_heat_casimir_derivative (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {s : ℝ} (hs : 0 < s) (x : Amb n) :
    let W := fun r => tensorRotationHeat hn (Real.toNNReal r) V
    HasDerivAt (fun r => W r x) (tensorCasimirField (W s) x) s := by
  let W := fun r => tensorRotationHeat hn (Real.toNNReal r) V
  let G := fun r => tensorCasimirField (W r) x
  have hG : Continuous G := tensorCasimirField_heat_time_continuous hn hV x
  have h := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 s)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  apply (h.add_const (V x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with r hr
  change W r x = (∫ l in 0..r,G l)+V x
  rw [tensor_heat_casimir_primitive hn hV (mem_Ioi.mp hr).le x,sub_add_cancel]

end YauGap.Selection
