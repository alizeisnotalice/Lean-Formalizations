module

public import Gap.Geometry.PointwiseRoundBochner
public import Gap.Endpoint.ProjectionPairing
public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Angular.LocalCaccioppoli
public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The gradient of the squared round gradient is the differentiated
physical norm, with the covariant Hessian in its first derivative. -/
theorem round_grad_gradient_norm_sq (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    gradS (fun y => ‖gradS f y‖^2) x = (2 : ℝ) • hessS f x (gradS f x) := by
  let Y := gradS f
  have hY := contDiff_gradS hf
  apply ext_inner_right ℝ
  intro u
  have q : HasFDerivAt (fun y => ‖Y y‖^2) _ x :=
    ((hY.differentiable (by simp) x).hasFDerivAt).norm_sq
  have hg : ContinuousLinearMap.comp (toDual ℝ (Amb n) (gradient (fun y => ‖Y y‖^2) x))
      (proj x) = (fderiv ℝ (fun y => ‖Y y‖^2) x).comp (proj x) := by
    congr 1
    exact q.differentiableAt.hasGradientAt.hasFDerivAt.fderiv.symm
  change ⟪proj x (gradient (fun y => ‖Y y‖^2) x),u⟫_ℝ =
    ⟪(2 : ℝ) • hessS f x (Y x),u⟫_ℝ
  rw [proj_inner_swap,real_inner_smul_left]
  change (toDual ℝ (Amb n) (gradient (fun y => ‖Y y‖^2) x)).comp (proj x) u = _
  rw [hg,q.fderiv]
  simp only [ContinuousLinearMap.comp_apply,two_nsmul,add_apply,innerSL_apply_apply,← two_mul]
  change 2 * ⟪Y x,fderiv ℝ Y x (proj x u)⟫_ℝ = _
  have hP : proj x (Y x) = Y x := proj_idempotent hn hx _
  rw [hessS_symmetric hn hx hf]
  change 2 * ⟪Y x,fderiv ℝ Y x (proj x u)⟫_ℝ =
    2 * ⟪Y x,proj x (fderiv ℝ Y x (proj x u))⟫_ℝ
  rw [← proj_inner_swap,hP]

private theorem round_quadratic_le_hilbert_schmidt (T : End n) (v : Amb n) :
    |⟪T v,v⟫_ℝ| ≤ ‖Geometry.tensorCoordinates T‖*‖v‖^2 := by
  let R := (innerSL ℝ v).smulRight v
  have hr (u w : Amb n) : ⟪R u,w⟫_ℝ = ⟪u,R w⟫_ℝ := by
    change ⟪⟪v,u⟫_ℝ • v,w⟫_ℝ = ⟪u,⟪v,w⟫_ℝ • v⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm v u,mul_comm]
  have hC : T.comp R = (innerSL ℝ v).smulRight (T v) := by
    ext1 u
    exact map_smul T _ _
  have hEq : ⟪Geometry.tensorCoordinates T,Geometry.tensorCoordinates R⟫_ℝ = ⟪T v,v⟫_ℝ := by
    rw [tensor_inner_eq_trace T R hr]
    change LinearMap.trace ℝ (Amb n) (R.toLinearMap.comp T.toLinearMap) = _
    rw [LinearMap.trace_comp_comm',← ContinuousLinearMap.toLinearMap_comp,hC,Recovery.trace_round_rankOne]
    exact real_inner_comm _ _
  have hR : ‖Geometry.tensorCoordinates R‖=‖v‖^2 := by
    rw [← Real.sqrt_sq (norm_nonneg (Geometry.tensorCoordinates R))]
    change Real.sqrt (hsSq R) = _
    rw [rank_one_hs_sq,← pow_two,Real.sqrt_sq (sq_nonneg _)]
  rw [← hEq,← hR]
  exact abs_real_inner_le_norm _ _

set_option maxHeartbeats 650000 in
/-- A bounded smooth round function has a fourth-order gradient
integral controlled by its genuine second-order graph energy. -/
theorem round_gradient_fourth_budget (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ B) :
    (∫ x,‖gradS f x‖^4 ∂round n) ≤
      2*B^2*(∫ x,(lapS f x)^2+4*hsSq (hessS f x) ∂round n) := by
  let μ := round n
  let v := gradS f
  let a x := ‖v x‖^2
  let Δ := lapS f
  let H := hessS f
  let r x := ⟪H x (v x),v x⟫_ℝ
  let P x := -(f x*Δ x*a x)-2*f x*r x
  let E x := (Δ x)^2+4*hsSq (H x)
  let hvol := isotropic_round_stress hn
  have hv := contDiff_gradS hf
  have ha : ContDiff ℝ ∞ a := hv.norm_sq ℝ
  have hH : ContDiff ℝ ∞ H := contDiff_covD hv
  have hD : ContDiff ℝ ∞ Δ := Geometry.contDiff_lapS hf
  have hr : Continuous r := (hH.continuous.clm_apply hv.continuous).inner hv.continuous
  have hP : Continuous P := ((hf.continuous.mul hD.continuous).mul ha.continuous).neg.sub
    ((hf.continuous.const_mul 2).mul hr)
  have hE : Continuous E := (hD.continuous.pow 2).add
    (((tensorCoordinatesCLM n).continuous.comp hH.continuous).norm.pow 2 |>.const_mul 4)
  have hAA : Integrable (fun x => a x^2) μ := hvol.integrable (ha.continuous.pow 2)
  have hFA : Integrable (fun x => 2*f x*r x) μ := hvol.integrable ((hf.continuous.const_mul 2).mul hr)
  have hDA : Integrable (fun x => -(f x*Δ x*a x)) μ :=
    hvol.integrable ((hf.continuous.mul hD.continuous).mul ha.continuous).neg
  have hg := round_green hn hf (hf.mul ha)
  have hLeft : (∫ x,⟪v x,gradS (f*a) x⟫_ℝ ∂μ) =
      (∫ x,a x^2 ∂μ)+(∫ x,2*f x*r x ∂μ) := by
    rw [← integral_add hAA hFA]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [gradS_product_apply hf ha,round_grad_gradient_norm_sq hn hf hx,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    unfold a r v H
    rw [real_inner_comm (gradS f x) (hessS f x (gradS f x))]
    ring
  have hRight : -(∫ x,(f*a) x*Δ x ∂μ) = ∫ x,-(f x*Δ x*a x) ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by change -(f x*a x*Δ x) = _; ring
  change (∫ x,⟪v x,gradS (f*a) x⟫_ℝ ∂μ) = -(∫ x,(f*a) x*Δ x ∂μ) at hg
  rw [hLeft,hRight] at hg
  have hP' : (∫ x,a x^2 ∂μ) = ∫ x,P x ∂μ := by
    change _ = ∫ x,-(f x*Δ x*a x)-2*f x*r x ∂μ
    have he := integral_sub hDA hFA
    change (∫ x,-(f x*Δ x*a x)-2*f x*r x ∂μ) = _ at he
    rw [he]
    linarith only [hg]
  have hPoint : ∀ᵐ x ∂μ, P x ≤ (1/2)*a x^2+B^2*E x := by
    filter_upwards [round_support n] with x hx
    let d := |Δ x|
    let h := ‖Geometry.tensorCoordinates (H x)‖
    have hd : 0 ≤ d := abs_nonneg _
    have hh : 0 ≤ h := norm_nonneg _
    have hA : 0 ≤ a x := sq_nonneg _
    have hR : |r x| ≤ h*a x := round_quadratic_le_hilbert_schmidt (H x) (v x)
    have h₁ : -(f x*Δ x*a x) ≤ B*d*a x := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb x hx) hd) hA
    have h₂ : -(2*f x*r x) ≤ 2*B*(h*a x) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb x hx) (by norm_num)) hR
        (abs_nonneg _) (by positivity)
    change -(f x*Δ x*a x)-2*f x*r x ≤ _
    have hNice : B*d*a x+2*B*(h*a x) ≤ (1/2)*a x^2+B^2*(d^2+4*h^2) := by
      nlinarith only [sq_nonneg (a x-B*(d+2*h)),sq_nonneg (B*(d-2*h))]
    have he : d^2+4*h^2=E x := by unfold d h E hsSq; rw [sq_abs]
    nlinarith only [h₁,h₂,hNice,congrArg (fun v : ℝ => B^2*v) he]
  have hI := integral_mono_ae (hvol.integrable hP)
    ((hAA.const_mul (1/2)).add ((hvol.integrable hE).const_mul (B^2))) hPoint
  change (∫ x,P x ∂μ) ≤ ∫ x,(1/2)*a x^2+B^2*E x ∂μ at hI
  rw [← hP',integral_add (hAA.const_mul (1/2)) ((hvol.integrable hE).const_mul (B^2)),
    integral_const_mul,integral_const_mul] at hI
  have h4 : (∫ x,‖gradS f x‖^4 ∂μ) = ∫ x,a x^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold a v; ring
  rw [h4]
  exact (show (∫ x,a x^2 ∂μ) ≤ 2*B^2*(∫ x,E x ∂μ) by linarith only [hI])

end YauGap.Endpoint
