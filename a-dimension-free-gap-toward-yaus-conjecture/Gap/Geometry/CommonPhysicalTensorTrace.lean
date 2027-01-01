module

public import Gap.Geometry.WeakLocalMetricTrace

/-! # The physical weak local tensor is trace-free at every positive time -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Moving YauGap.Recovery YauGap.Endpoint
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1200000 in
theorem common_physical_tensor_trace_zero (B : Transport.Range S c C T)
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
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    tensorVolumeTrace n (Q.correctedTensor hh.1 (Real.log t)) = 0 := by
  have hZ : Q.correctedTensor hh.1 (Real.log t) ∈ smoothTensorLTwoSpace n :=
    localSymProjection_mem _
  apply tensorVolumeTrace_zero_of_metric hn hZ
  intro φ hφ
  rw [common_physical_tensor_scalar_test B hT₁ hh hG Q hC hR hK ht (metricTest hn hφ)]
  have hcoef := localTensorScalarTest_metric_zero hn pair (mul_pos hh.1 ht.1) hφ
  have hEq : (fun x => (ρ x*g t x)*localTensorScalarTest hn (h*t) A (metricTest hn hφ) x) =ᵐ[round n]
      (fun _x => (0 : ℝ)) := by
    filter_upwards [hcoef] with x hx
    change localTensorScalarTest hn (h*t) A (metricTest hn hφ) x = 0 at hx
    rw [hx,mul_zero]
  rw [integral_congr_ae hEq,integral_zero]

end YauGap.Geometry
