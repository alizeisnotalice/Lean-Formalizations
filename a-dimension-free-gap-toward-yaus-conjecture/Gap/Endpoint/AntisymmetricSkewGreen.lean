module

public import Gap.Endpoint.AntisymmetricCovariantJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {ρ f g : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 950000 in
/-- The antisymmetric product case of (M:2), with its final divergence
integrated by parts. This formulation uses only the second-order round
graph coordinates and is stable under bounded strong approximation. -/
theorem actual_antisymmetric_skew_green (hn : 0 < n) (pair : SmoothPair ρ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {s : ℝ} (hs : s ≠ 0) :
    let U := antisymmetricGradient f g
    let q x := -s*(f x*lapS g x-g x*lapS f x)
    let H := antisymmetricHessian f g
    let G := covD U
    s^2*(∫ x,‖wedgeComponents (gradS f x) (gradS g x)‖^2 ∂round n) =
      (∫ x,hsSq (s • H x+q x • complement A x) ∂round n)+
      (∫ x,(q x)^2*(1-hsSq (complement A x)) ∂round n)+
      s^2*(∫ x,‖U x‖^2 ∂round n)+
      2*s*(∫ x,⟪Geometry.tensorCoordinates (q x • A x),
        Geometry.tensorCoordinates (G x)⟫_ℝ ∂round n) := by
  let μ := round n
  let U := antisymmetricGradient f g
  let q x := -s*(f x*lapS g x-g x*lapS f x)
  let H := antisymmetricHessian f g
  let G := covD U
  let P x := q x • complement A x
  let T x := q x • A x
  have hU := antisymmetricGradient_smooth hf hg
  have hUT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪U x,x⟫_ℝ=0 :=
    antisymmetricGradient_tangent hn f g hx
  have hq : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((hf.mul (Geometry.contDiff_lapS hg)).sub (hg.mul (Geometry.contDiff_lapS hf)))
  have hP : ContDiff ℝ ∞ P := hq.smul (contDiff_proj.sub pair.2.1)
  have hT : ContDiff ℝ ∞ T := hq.smul pair.2.1
  have hPTan (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v : Amb n) : ⟪P x v,x⟫_ℝ=0 := by
    have hA := (pair.2.2.2 x hx).2.1
    change ⟪q x • (proj x v-A x v),x⟫_ℝ=0
    rw [real_inner_smul_left,inner_sub_left,proj_tangent hn hx,hA.2.1,hA.1,inner_zero_right,sub_zero,mul_zero]
  have hPRad (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : P x x=0 := by
    change q x • (proj x x-A x x)=0
    rw [proj_position_zero hn hx,(pair.2.2.2 x hx).2.1.1,sub_self,smul_zero]
  have hPSym (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v w : Amb n) :
      ⟪P x v,w⟫_ℝ=⟪v,P x w⟫_ℝ := by
    change ⟪q x • complement A x v,w⟫_ℝ=⟪v,q x • complement A x w⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,complement_symmetric (pair.2.2.2 x hx).2.1]
  have hQ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      LinearMap.trace ℝ (Amb n) (P x).toLinearMap=q x ∧ q x=-s*divS U x := by
    constructor
    · unfold P
      rw [ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul,
        trace_complement hn hx (pair.2.2.2 x hx).2.1,mul_one]
    · rw [antisymmetricGradient_div hn hf hg hx]
  have hBase := round_skew_gradient hn s hs hU hP hq hUT hPTan hPRad hPSym hQ
  have hTident : (fun x => q x • proj x-P x)=T := by
    funext x
    change q x • proj x-q x • (proj x-A x)=q x • A x
    rw [smul_sub]
    abel
  have hGreen := divTensor_green hn hT hU hUT
    (fun x hx v => by
      have hA := (pair.2.2.2 x hx).2.1
      change ⟪q x • A x v,x⟫_ℝ=0
      rw [real_inner_smul_left,hA.2.1,hA.1,inner_zero_right,mul_zero])
    (fun x hx => by change q x • A x x=0; rw [(pair.2.2.2 x hx).2.1.1,smul_zero])
    (fun x hx u v => by
      change ⟪q x • A x u,v⟫_ℝ=⟪u,q x • A x v⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_right,(pair.2.2.2 x hx).2.1.2.1])
  have hLeft :
      (∫ x,tensorSq (skewPart (orthonormalMatrix (G x))) ∂μ) =
        ∫ x,‖wedgeComponents (gradS f x) (gradS g x)‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change tensorSq (skewPart (orthonormalMatrix (covD U x)))=_
    rw [(antisymmetricGradient_sym_skew hn hf hg hx).2,tensorSq_orthonormalMatrix]
    change ‖Geometry.tensorCoordinates (antisymmetricGradientTensor (gradS f x) (gradS g x))‖^2 = _
    rw [antisymmetricGradientTensor_coord]
  have hRight :
      (∫ x,tensorSq (s • symPart (orthonormalMatrix (G x))+orthonormalMatrix (P x)) ∂μ) =
        ∫ x,hsSq (s • H x+P x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change tensorSq (s • symPart (orthonormalMatrix (covD U x))+orthonormalMatrix (P x))=_
    rw [(antisymmetricGradient_sym_skew hn hf hg hx).1,← tensorSq_orthonormalMatrix]
    congr 1
    ext i j
    change s*⟪coordinateVector j,H x (coordinateVector i)⟫_ℝ+
      ⟪coordinateVector j,P x (coordinateVector i)⟫_ℝ =
      ⟪coordinateVector j,s • H x (coordinateVector i)+P x (coordinateVector i)⟫_ℝ
    rw [inner_add_right,real_inner_smul_right]
  have hDiff :
      (∫ x,(q x)^2-tensorSq (orthonormalMatrix (P x)) ∂μ) =
        ∫ x,(q x)^2*(1-hsSq (complement A x)) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (q x)^2-tensorSq (orthonormalMatrix (P x))=(q x)^2*(1-hsSq (complement A x))
      rw [tensorSq_orthonormalMatrix,show P x=q x • complement A x from rfl,hsSq_smul]
      ring
  change s^2*(∫ x,tensorSq (skewPart (orthonormalMatrix (G x))) ∂μ) =
    (∫ x,tensorSq (s • symPart (orthonormalMatrix (G x))+orthonormalMatrix (P x)) ∂μ)+
    (∫ x,(q x)^2-tensorSq (orthonormalMatrix (P x)) ∂μ)+s^2*(∫ x,‖U x‖^2 ∂μ)-
      2*s*(∫ x,⟪divTensor (fun x => q x • proj x-P x) x,U x⟫_ℝ ∂μ) at hBase
  have hG' : (∫ x, ⟪divTensor T x,U x⟫_ℝ ∂μ) =
      -(∫ x,⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (G x)⟫_ℝ ∂μ) := by
    linarith only [hGreen]
  rw [hLeft,hRight,hDiff,hTident,hG'] at hBase
  change _ = _+_+_+2*s*(∫ x,⟪Geometry.tensorCoordinates (T x),
    Geometry.tensorCoordinates (G x)⟫_ℝ ∂μ)
  linarith only [hBase]

end YauGap.Endpoint
