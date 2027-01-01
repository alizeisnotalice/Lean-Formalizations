module

public import Gap.Angular.TensorHeatForm
public import Gap.Angular.RotationJointGenerator

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorHeat_normSq_hasDerivWithin (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {s : ℝ} (hs : 0 ≤ s) :
    let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
    HasDerivWithinAt (fun r ↦ hsSq (Q r x))
      (2 * ⟪tensorCoordinates (Q s x),tensorCoordinates (tensorCasimirField (Q s) x)⟫_ℝ)
      (Ici s) s := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let D := tensorCasimirField (Q s) x
  let A (p : Fin (n+2) × Fin (n+2)) (r : ℝ) := ⟪b p.2,Q r x (b p.1)⟫_ℝ
  let B (p : Fin (n+2) × Fin (n+2)) := ⟪b p.2,D (b p.1)⟫_ℝ
  have hA (p : Fin (n+2) × Fin (n+2)) : HasDerivWithinAt (A p) (B p) (Ici s) s :=
    round_tensor_heat_derivative_right hn hV hTan hSym hx (b p.2) (b p.1) hs
  have hD := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun p _ ↦ (hA p).pow 2)
  have hSq (r : ℝ) : hsSq (Q r x) = ∑ p, A p r ^ 2 := by
    unfold hsSq
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hInner : ⟪tensorCoordinates (Q s x),tensorCoordinates D⟫_ℝ =
      ∑ p, A p s*B p := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro p _
    simp only [RCLike.inner_apply,RCLike.conj_to_real]
    change B p * A p s = _
    ring
  change HasDerivWithinAt (fun r ↦ hsSq (Q r x))
      (2 * ⟪tensorCoordinates (Q s x),tensorCoordinates D⟫_ℝ) (Ici s) s
  simp_rw [hSq,hInner]
  apply hD.congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem jointIntegrable_round_time {t : ℝ} (f : Amb n × ℝ → ℝ)
    (hf : Continuous f) :
    Integrable f ((round n).prod (volume.restrict (Ioc 0 t))) := by
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx ↦
        (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr ↦ ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩))
  have hi := hf.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem he] at hi

theorem jointIntervalIntegrable_round_time {t : ℝ} (ht : 0 ≤ t)
    {f : Amb n × ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun r ↦ ∫ x, f (x,r) ∂round n) volume 0 t := by
  have hi := jointIntegrable_round_time (t := t) f hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact hi.integral_prod_right

private theorem integrate_round_pointwise_time {t : ℝ} (ht : 0 ≤ t)
    {F G : Amb n → ℝ} (hF : Integrable F (round n)) (hG : Integrable G (round n))
    {d : Amb n × ℝ → ℝ} (hd : Continuous d)
    (h : ∀ x, ‖x‖ = Real.sqrt n → F x-G x = ∫ r in 0..t, d (x,r)) :
    (∫ x, F x ∂round n) - (∫ x, G x ∂round n) = ∫ r in 0..t, ∫ x, d (x,r) ∂round n := by
  have hi := jointIntegrable_round_time (t := t) d hd
  rw [← integral_sub hF hG,integral_congr_ae ((round_support n).mono h)]
  simp only [intervalIntegral.integral_of_le ht]
  exact integral_integral_swap hi

private theorem pointwise_tensorHeat_time_identity (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
    hsSq (Q t x) - hsSq (V x) = ∫ r in 0..t,
      2 * ⟪tensorCoordinates (Q r x),tensorCoordinates (tensorCasimirField (Q r) x)⟫_ℝ := by
  dsimp only
  let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let d := fun r : ℝ ↦
    2 * ⟪tensorCoordinates (Q r x),tensorCoordinates (tensorCasimirField (Q r) x)⟫_ℝ
  let L : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  have hQ : Continuous (fun r : ℝ ↦ Q r x) :=
    tensorHeatLaw_integral_continuous hn (continuous_rotateTensor hV.continuous x)
  have hΓ : Continuous (fun r : ℝ ↦ tensorCasimirField (Q r) x) :=
    tensorCasimirField_heat_time_continuous hn hV x
  have hd : Continuous d := continuous_const.mul ((hL.comp hQ).inner (hL.comp hΓ))
  have hQX : Continuous (fun r ↦ hsSq (Q r x)) := continuous_hsSq.comp hQ
  have hRt (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt (fun v ↦ hsSq (Q v x)) (d r) (Ioi r) r :=
    (tensorHeat_normSq_hasDerivWithin hn hV hTan hSym hx hr.1.le).mono (fun _ hz ↦ hz.le)
  have hCore : (∫ r in 0..t, d r) = hsSq (Q t x) - hsSq (Q 0 x) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      hQX.continuousOn (fun r hr ↦ hRt r hr) (hd.intervalIntegrable 0 t)
  have h0 : Q 0 = V := by simp [Q]
  rw [h0] at hCore
  exact hCore.symm

noncomputable def tensorHeatCasimirPair (hn : 0 < n) (V : Amb n → End n)
    (p : Amb n × ℝ) : ℝ :=
  let Q := tensorRotationHeat hn (Real.toNNReal p.2) V
  ⟪tensorCoordinates (Q p.1),tensorCoordinates (tensorCasimirField Q p.1)⟫_ℝ

theorem continuous_tensorHeatCasimirPair (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) : Continuous (tensorHeatCasimirPair hn V) := by
  let L : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  let U : ℝ × Amb n → End n := fun p ↦ tensorRotationHeat hn (Real.toNNReal p.1) V p.2
  let J : ℝ × Amb n → End n := fun p ↦ tensorCasimirField (tensorRotationHeat hn (Real.toNNReal p.1) V) p.2
  have hU : Continuous U := tensorRotationHeat_joint_continuous hn hV.continuous
  have hJ : Continuous J := tensorCasimirField_joint_continuous hn hV
  let F : ℝ × Amb n → ℝ := fun p ↦ ⟪L (U p),L (J p)⟫_ℝ
  have hF : Continuous F := (hL.comp hU).inner (hL.comp hJ)
  have hc : Continuous (F ∘ (Prod.swap : Amb n × ℝ → ℝ × Amb n)) := hF.comp continuous_swap
  convert hc using 1
  rfl

set_option maxHeartbeats 350000 in
theorem tensorHeat_pair_time_identity (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
    (∫ x, hsSq (Q t x) ∂round n) - (∫ x, hsSq (V x) ∂round n) =
      2 * ∫ r in 0..t, roundTensorPair n (Q r) (tensorCasimirField (Q r)) := by
  dsimp only
  let Q := fun r : ℝ ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let d := fun p : Amb n × ℝ ↦ 2 * tensorHeatCasimirPair hn V p
  have hd : Continuous d := (continuous_tensorHeatCasimirPair hn hV).const_mul 2
  have hFTC (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      hsSq (Q t x) - hsSq (V x) = ∫ r in 0..t, d (x,r) :=
    pointwise_tensorHeat_time_identity hn hV hTan hSym ht hx
  have hVol := isotropic_round_stress hn
  have hIt : Integrable (fun x ↦ hsSq (Q t x)) (round n) :=
    hVol.integrable (continuous_hsSq.comp (tensorRotationHeat_continuous hn _ hV.continuous))
  have hIV : Integrable (fun x ↦ hsSq (V x)) (round n) :=
    hVol.integrable (continuous_hsSq.comp hV.continuous)
  change (∫ x, hsSq (Q t x) ∂round n) - (∫ x, hsSq (V x) ∂round n) =
      2 * ∫ r in 0..t, roundTensorPair n (Q r) (tensorCasimirField (Q r))
  have hEq : (∫ x, hsSq (Q t x) ∂round n) - (∫ x, hsSq (V x) ∂round n) =
      ∫ r in 0..t, ∫ x, d (x,r) ∂round n :=
    integrate_round_pointwise_time ht hIt hIV hd hFTC
  refine hEq.trans ?_
  simp only [d,integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

end YauGap.Geometry
