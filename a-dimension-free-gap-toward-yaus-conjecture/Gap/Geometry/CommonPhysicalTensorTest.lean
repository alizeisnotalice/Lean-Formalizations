module

public import Gap.Geometry.CommonPhysicalTensorM18
public import Gap.Geometry.WeakLocalTensorHessianTest

/-! # Literal weak scalar Hessian and tensor heat interpretation of the physical output -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Moving YauGap.Recovery YauGap.Endpoint
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1200000 in
theorem common_physical_tensor_scalar_test (B : Transport.Range S c C T)
    (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1)
    {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n}
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (Q : WeakLocalMovingLoads hn (commonMovingHeatLevel S B.hs) (Components.radius c C) T h)
    (hC : Q.curl = commonWeakCurlTrajectory hn pair T h hT₁ hh hG)
    (hR : ∀ r, Real.exp r ≤ T → ∀ W : SmoothTangent n,
      ⟪Q.current r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ =
        ∫ x, ⟪A x (d (Real.exp r) x),W.val x⟫_ℝ ∂weighted ρ)
    (hK : ∀ r, Real.exp r ≤ T → TensorDistributionLoad (Q.curvature r)
      (tensorCurvatureSource (normalChargeTensor ρ A (g (Real.exp r)))))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (W : SmoothSymTangentTensorFields n) :
    ⟪Q.correctedTensor hh.1 (Real.log t),smoothSymTangentToLp W⟫_ℝ =
      ∫ x, (ρ x*g t x)*localTensorScalarTest hn (h*t) A W x ∂round n := by
  let r := Real.log t
  have hr₀ : Real.exp r = t := Real.exp_log ht.1
  have hr : Real.exp r ≤ T := hr₀.trans_le ht.2
  have hl : 0 < h*Real.exp r := mul_pos hh.1 (Real.exp_pos _)
  have hl₁ : h*Real.exp r ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le hh.2).trans (hr.trans hT₁)
  let C := roundWeakCurl hn (weakNormalChargeTensor hn pair (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩)) hl hl₁
  have hcurl : Q.curl r = C := by
    rw [hC,commonWeakCurlTrajectory,dite_eq_left hr]
  have hPair := weakLocalCorrectedTensor_actual_source_pair hn pair (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩)
    hl hl₁ hl.le (Q.current r) (Q.curvature r) (hR r hr) (hK r hr) W
  change ⟪weakLocalCorrectedTensor hn (Q.currentJet hh.1 r) (Q.curvatureJet hh.1 r) (Q.curlJet hh.1 r),
    smoothSymTangentToLp W⟫_ℝ = _
  let X := rankThreeRescale n hl (rankThreeDistributionPrimitive hn hl hl.le C)
  let J : rankThreeRoundH1JetClosure n :=
    ⟨X.val,(RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ X.property⟩
  have hJ : Q.curlJet hh.1 r = J := by
    apply Subtype.ext
    change (rankThreeRescale n hl (rankThreeDistributionPrimitive hn hl hl.le (Q.curl r))).val = X.val
    unfold X
    rw [hcurl]
  rw [hJ]
  calc
    _ = localTensorWeakSourcesPair hn (h*Real.exp r) ρ (g (Real.exp r)) A (d (Real.exp r)) W := by
      simpa only [WeakLocalMovingLoads.currentJet,WeakLocalMovingLoads.curvatureJet,J,X,C] using hPair
    _ = _ := by rw [weak_local_tensor_hessian_test hn pair (hG _ ⟨Real.exp_pos _,hr⟩) hl W,hr₀]

end YauGap.Geometry
