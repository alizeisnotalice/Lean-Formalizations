module

public import Gap.Angular.LocalCasimirPolar
public import Gap.Angular.TensorHeatTimeIdentity

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem pointwise_round_tensor_heat_linearFTC (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    (Z : End n) {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let Q r := tensorRotationHeat hn (Real.toNNReal r) V
    ⟪tensorCoordinates Z,tensorCoordinates (Q t x)⟫_ℝ-⟪tensorCoordinates Z,tensorCoordinates (V x)⟫_ℝ =
      ∫ r in 0..t, ⟪tensorCoordinates Z,tensorCoordinates (tensorCasimirField (Q r) x)⟫_ℝ := by
  let Q r := tensorRotationHeat hn (Real.toNNReal r) V
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  let F r := ⟪L Z,L (Q r x)⟫_ℝ
  let D r := ⟪L Z,L (tensorCasimirField (Q r) x)⟫_ℝ
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  have hQ : Continuous (fun r : ℝ ↦ Q r x) :=
    tensorHeatLaw_integral_continuous hn (continuous_rotateTensor hV.continuous x)
  have hΓ : Continuous (fun r : ℝ ↦ tensorCasimirField (Q r) x) :=
    tensorCasimirField_heat_time_continuous hn hV x
  have hF : Continuous F := continuous_const.inner (hL.comp hQ)
  have hD : Continuous D := continuous_const.inner (hL.comp hΓ)
  have hDiff (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivWithinAt F (D r) (Ioi r) r := by
    have hElem (i : Fin (n+2) × Fin (n+2)) :
        HasDerivWithinAt (fun s ↦ ⟪e i.2,Q s x (e i.1)⟫_ℝ)
          ⟪e i.2,tensorCasimirField (Q r) x (e i.1)⟫_ℝ (Ioi r) r :=
      (round_tensor_heat_derivative_right hn hV hTan hSym hx (e i.2) (e i.1) hr.1.le).mono
        fun _ hy ↦ hy.le
    have hSum := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun i _ ↦ (hElem i).const_mul ⟪e i.2,Z (e i.1)⟫_ℝ)
    have he (T : End n) : ⟪L Z,L T⟫_ℝ =
        ∑ i : Fin (n+2) × Fin (n+2), ⟪e i.2,Z (e i.1)⟫_ℝ*⟪e i.2,T (e i.1)⟫_ℝ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [RCLike.inner_apply,RCLike.conj_to_real]
      change ⟪e i.2,T (e i.1)⟫_ℝ*⟪e i.2,Z (e i.1)⟫_ℝ = _
      exact mul_comm _ _
    convert hSum using 1
    · exact funext fun s ↦ he (Q s x)
    · exact he (tensorCasimirField (Q r) x)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    hF.continuousOn (fun r hr ↦ hDiff r hr) (hD.intervalIntegrable 0 t)
  have hZero : Q 0 = V := by simp [Q]
  simpa only [F,hZero] using hFTC.symm

theorem local_jointIntegrable_round_time {t : ℝ} (f : Amb n × ℝ → ℝ)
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

theorem local_integrate_round_pointwise_time {t : ℝ} (ht : 0 ≤ t)
    {F G : Amb n → ℝ} (hF : Integrable F (round n)) (hG : Integrable G (round n))
    {d : Amb n × ℝ → ℝ} (hd : Continuous d)
    (h : ∀ x, ‖x‖ = Real.sqrt n → F x-G x = ∫ r in 0..t, d (x,r)) :
    (∫ x, F x ∂round n) - (∫ x, G x ∂round n) = ∫ r in 0..t, ∫ x, d (x,r) ∂round n := by
  have hi := local_jointIntegrable_round_time (t := t) d hd
  rw [← integral_sub hF hG,integral_congr_ae ((round_support n).mono h)]
  simp only [intervalIntegral.integral_of_le ht]
  exact integral_integral_swap hi

set_option maxHeartbeats 200000 in
theorem round_tensor_heat_linearFTC (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : Continuous W) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let Q r := tensorRotationHeat hn (Real.toNNReal r) V
    roundTensorPair n W (Q t)-roundTensorPair n W V =
      ∫ r in 0..t, roundTensorPair n W (tensorCasimirField (Q r)) := by
  let Q : ℝ → Amb n → End n := fun r ↦ tensorRotationHeat hn (Real.toNNReal r) V
  let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  let d (p : Amb n × ℝ) := ⟪J (W p.1),J (tensorCasimirField (Q p.2) p.1)⟫_ℝ
  have hJ : Continuous J := LinearMap.continuous_of_finiteDimensional _
  let C : ℝ × Amb n → End n := fun p ↦ tensorCasimirField (Q p.1) p.2
  have hC : Continuous C := tensorCasimirField_joint_continuous hn hV
  let Cs : Amb n × ℝ → End n := C ∘ Prod.swap
  have hCs : Continuous Cs := hC.comp (continuous_swap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n))
  let Ws : Amb n × ℝ → End n := W ∘ Prod.fst
  have hWs : Continuous Ws := hW.comp continuous_fst
  have hD : Continuous d := (hJ.comp hWs).inner (hJ.comp hCs)
  let hVol := isotropic_round_stress hn
  have hQt : Integrable (fun x ↦ ⟪J (W x),J (Q t x)⟫_ℝ) (round n) :=
    hVol.integrable (continuous_tensorPair hW (tensorRotationHeat_continuous hn _ hV.continuous))
  have h0 : Integrable (fun x ↦ ⟪J (W x),J (V x)⟫_ℝ) (round n) :=
    hVol.integrable (continuous_tensorPair hW hV.continuous)
  exact local_integrate_round_pointwise_time ht hQt h0 hD
    (fun x hx ↦ pointwise_round_tensor_heat_linearFTC hn hV hTan hSym (W x) ht hx)

end YauGap.Geometry
