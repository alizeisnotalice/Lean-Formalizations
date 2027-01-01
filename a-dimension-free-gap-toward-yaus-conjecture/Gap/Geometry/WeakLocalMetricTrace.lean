module

public import Gap.Geometry.LocalTensorMetricTest

/-! # The actual weak corrected tensor has zero trace in volume L² -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def metricScalarLp {φ : Amb n → ℝ} (hφ : Continuous φ) : Lp ℝ 2 (round n) :=
  (memLp_roundSupport (round_support n) hφ).toLp φ

theorem metricScalarLp_ae {φ : Amb n → ℝ} (hφ : Continuous φ) :
    metricScalarLp hφ =ᵐ[round n] φ := (memLp_roundSupport (round_support n) hφ).coeFn_toLp

theorem tensorVolumeTrace_smooth (U : SmoothSymTangentTensorFields n) :
    tensorVolumeTrace n (smoothSymTangentToLp U) =ᵐ[round n] roundTensorTrace U.val := by
  filter_upwards [tensorVolumeTrace_ae (smoothSymTangentToLp U),smoothSymTangentToLp_ae U] with x h₁ h₂
  rw [h₁,h₂,real_inner_comm,tensor_inner_eq_trace _ _ (fun _ _ => rfl)]
  rfl

theorem metricTest_trace_pair (hn : 0 < n) {Z : Lp (TensorCoordinates n) 2 (round n)}
    (hZ : Z ∈ smoothTensorLTwoSpace n) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ⟪Z,smoothSymTangentToLp (metricTest hn hφ)⟫_ℝ =
      ⟪tensorVolumeTrace n Z,metricScalarLp hφ.continuous⟫_ℝ := by
  have hEq (U : SmoothSymTangentTensorFields n) :
      ⟪smoothSymTangentToLp U,smoothSymTangentToLp (metricTest hn hφ)⟫_ℝ =
        ⟪tensorVolumeTrace n (smoothSymTangentToLp U),metricScalarLp hφ.continuous⟫_ℝ := by
    rw [roundL2_inner_of_ae (tensorVolumeTrace_smooth U) (metricScalarLp_ae hφ.continuous)]
    have hPair : ⟪smoothSymTangentToLp U,smoothSymTangentToLp (metricTest hn hφ)⟫_ℝ =
        roundTensorPair n U.val (metricTest hn hφ).val := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [smoothSymTangentToLp_ae U,smoothSymTangentToLp_ae (metricTest hn hφ)] with x hu hv
      rw [hu,hv]
    rw [hPair,round_tensor_pair_metric_trace hn (smoothSymTangent U).2.1 hφ]
    simp_rw [mul_comm,roundTensorTrace]
  have hC : IsClosed {Y : Lp (TensorCoordinates n) 2 (round n) |
      ⟪Y,smoothSymTangentToLp (metricTest hn hφ)⟫_ℝ =
        ⟪tensorVolumeTrace n Y,metricScalarLp hφ.continuous⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) ((tensorVolumeTrace n).continuous.inner continuous_const)
  refine closure_minimal ?_ hC hZ
  rintro _ ⟨U,rfl⟩
  exact hEq U

theorem tensorVolumeTrace_zero_of_metric (hn : 0 < n) {Z : Lp (TensorCoordinates n) 2 (round n)}
    (hZ : Z ∈ smoothTensorLTwoSpace n)
    (h : ∀ (φ : Amb n → ℝ) (hφ : ContDiff ℝ ∞ φ),
      ⟪Z,smoothSymTangentToLp (metricTest hn hφ)⟫_ℝ = 0) : tensorVolumeTrace n Z = 0 := by
  let R := tensorVolumeTrace n Z
  have hC : IsClosed {Y : Lp (TensorCoordinates n) 2 (round n) | ⟪R,tensorVolumeTrace n Y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner (tensorVolumeTrace n).continuous) continuous_const
  have hp : Z ∈ {Y : Lp (TensorCoordinates n) 2 (round n) | ⟪R,tensorVolumeTrace n Y⟫_ℝ = 0} := by
    refine closure_minimal ?_ hC hZ
    rintro _ ⟨U,rfl⟩
    let φ := roundTensorTrace (U : SmoothSymTangentTensorFields n).val
    have hφ := contDiff_roundTensorTrace (smoothSymTangent U).1
    have hEq : metricScalarLp hφ.continuous = tensorVolumeTrace n (smoothSymTangentToLp U) :=
      Lp.ext ((metricScalarLp_ae hφ.continuous).trans (tensorVolumeTrace_smooth U).symm)
    change ⟪R,tensorVolumeTrace n (smoothSymTangentToLp U)⟫_ℝ = 0
    rw [← hEq,← metricTest_trace_pair hn hZ hφ]
    exact h φ hφ
  change ⟪R,R⟫_ℝ = 0 at hp
  exact inner_self_eq_zero.mp hp

end YauGap.Geometry
