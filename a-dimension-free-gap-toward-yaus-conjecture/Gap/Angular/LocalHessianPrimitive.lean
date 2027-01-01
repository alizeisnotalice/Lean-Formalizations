module

public import Gap.Angular.LocalScalarTimePairing
public import Gap.Recovery.AnnulusNormalSource

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery YauGap.Transfer YauGap.Endpoint YauGap.Selection

variable {n : ℕ}

theorem round_hess_tensor_green (hn : 0 < n) {f : Amb n → ℝ} {V : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ) :
    roundTensorPair n (hessS f) V = -(∫ x, ⟪gradS f x,divTensor V x⟫_ℝ ∂round n) := by
  rw [roundTensorPair_comm]
  have h := divTensor_green hn hV (contDiff_gradS hf) (fun _ hx ↦ proj_tangent hn hx _)
    (fun x hx ↦ (hTan x hx).2) (fun x hx ↦ (hTan x hx).1)
    (fun x hx u v ↦ (real_inner_comm _ _).trans (hSym x hx v u))
  refine h.trans ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)

theorem round_hess_tensor_green_twice (hn : 0 < n) {f : Amb n → ℝ} {V : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ) :
    roundTensorPair n (hessS f) V = ∫ x, f x*divS (divTensor V) x ∂round n := by
  rw [round_hess_tensor_green hn hf hV hTan hSym,
    round_grad_div_green hn hf (contDiff_divTensor hV) (fun _ hx ↦ divTensor_tangent hn V hx),neg_neg]

theorem round_heat_primitive_hessian_pairing (hn : 0 < n) {f : Amb n → ℝ} {V : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s*roundTensorPair n (hessS (primitiveAt hn hf hs ht)) V =
      ∫ r in 0..t, roundTensorPair n (hessS f) (tensorRotationHeat hn (Real.toNNReal r) V) := by
  let U := primitiveAt hn hf hs ht
  let d (p : Amb n × ℝ) := scalarRotationHeat hn (Real.toNNReal p.2) f p.1 *
    divS (divTensor V) p.1
  have hU : ContDiff ℝ ∞ U := smooth_primitiveAt hn hf hs ht
  have hDiv := contDiff_divS (contDiff_divTensor hV)
  have hD : Continuous d := ((scalarRotationHeat_timeSpace_continuous hn hf.continuous).comp
    continuous_swap).mul (hDiv.continuous.comp continuous_fst)
  have hW (r : ℝ) : roundTensorPair n (hessS f) (tensorRotationHeat hn (Real.toNNReal r) V) =
      ∫ x,d (x,r) ∂round n := by
    have hfh := scalarRotationHeat_contDiff hn (Real.toNNReal r) hf
    have hH : ContDiff ℝ ∞ (hessS f) := contDiff_covD (contDiff_gradS hf)
    rw [roundTensorPair_heat_selfAdjoint hn (Real.toNNReal r) hH.continuous hV.continuous
      (fun x hx u v ↦ (real_inner_comm _ _).trans (hSym x hx v u)),
      ← funext (hessS_rotationHeat hn (Real.toNNReal r) hf)]
    exact round_hess_tensor_green_twice hn hfh hV hTan hSym
  rw [round_hess_tensor_green_twice hn hU hV hTan hSym,← integral_const_mul]
  simp_rw [hW]
  have hPoint : ∀ᵐ x ∂round n, s*(U x*divS (divTensor V) x) = ∫ r in 0..t,d (x,r) := by
    filter_upwards [round_support n] with x hx
    have hVal : U x = s⁻¹*Endpoint.roundHeatPrimitive n t f x := primitiveAt_value hn hf hs ht hx
    change s*(U x*divS (divTensor V) x) = ∫ r in 0..t,d (x,r)
    rw [hVal,Endpoint.roundHeatPrimitive]
    have hEq : (∫ r in 0..t, heatApply (Heat.kernel n) r f x) =
        ∫ r in 0..t, scalarRotationHeat hn (Real.toNNReal r) f x := by
      rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (scalarRotationHeat_eq_heatApply hn hr.1 hf.continuous hx).symm
    rw [hEq]
    change s*(s⁻¹*(∫ r in 0..t,scalarRotationHeat hn (Real.toNNReal r) f x)*divS (divTensor V) x) =
      ∫ r in 0..t, scalarRotationHeat hn (Real.toNNReal r) f x*divS (divTensor V) x
    rw [intervalIntegral.integral_mul_const]
    field_simp [hs.ne']
  rw [integral_congr_ae hPoint]
  simp only [intervalIntegral.integral_of_le ht.le]
  exact integral_integral_swap (local_jointIntegrable_round_time (t := t) d hD)

end YauGap.Geometry
