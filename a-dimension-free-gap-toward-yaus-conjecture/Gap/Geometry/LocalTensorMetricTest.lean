module

public import Gap.Geometry.CommonPhysicalTensorTest
public import Gap.Geometry.WeakLocalTensorTrace

/-! # The physical local corrected tensor annihilates every smooth metric test -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Moving YauGap.Recovery YauGap.Endpoint
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def metricTest (hn : 0 < n) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) : SmoothSymTangentTensorFields n :=
  ⟨fun x => φ x • proj x, hφ.smul contDiff_proj,
    (fun x hx => ⟨by
      change φ x • proj x x = 0
      rw [proj_position_zero hn hx,smul_zero], fun y => by
      change ⟪φ x • proj x y,x⟫_ℝ = 0
      rw [real_inner_smul_left,proj_tangent hn hx,mul_zero]⟩),
    fun x _hx u v => by
      change ⟪u,φ x • proj x v⟫_ℝ = ⟪v,φ x • proj x u⟫_ℝ
      rw [real_inner_smul_right,real_inner_smul_right,← proj_inner_swap x u v,
        real_inner_comm (proj x u)]⟩

theorem round_tensor_pair_metric_trace (hn : 0 < n) {U : Amb n → End n} (hU : TangentRoundTensor U)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    roundTensorPair n U (metricTest hn hφ).val =
      ∫ x, φ x * LinearMap.trace ℝ (Amb n) (U x).toLinearMap ∂round n := by
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hP : (proj x).comp (U x) = U x := by
    ext1 v
    change proj x (U x v) = U x v
    rw [proj_apply,real_inner_comm,(hU x hx).2 v,zero_smul,smul_zero,sub_zero]
  change ⟪tensorCoordinates (U x),tensorCoordinates (φ x • proj x)⟫_ℝ = _
  rw [map_smul,real_inner_smul_right,tensor_inner_eq_trace _ _ (proj_inner_swap x),hP]

set_option maxHeartbeats 950000 in
theorem localTensorScalarTest_metric_zero (hn : 0 < n) (pair : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    localTensorScalarTest hn l A (metricTest hn hφ) =ᵐ[round n] 0 := by
  let W := metricTest hn hφ
  let g := localTensorScalarTest hn l A W
  have hg : ContDiff ℝ ∞ g := localTensorScalarTest_smooth hn pair hl.le W
  let Z := localHeatCorrectedTensor hn pair hg zero_lt_one hl
  have hZ : TangentRoundTensor Z := (localHeatCorrectedTensor_geometry hn pair hg zero_lt_one hl).2.1
  have h0 : roundTensorPair n Z W.val = 0 := by
    unfold W
    rw [round_tensor_pair_metric_trace hn hZ hφ]
    calc
      _ = ∫ _x : Amb n, (0 : ℝ) ∂round n := by
        apply integral_congr_ae
        filter_upwards [round_support n] with x hx
        change φ x * roundTensorTrace Z x = 0
        have htr : roundTensorTrace Z x = 0 := localHeatCorrectedTensor_trace_zero hn pair hg zero_lt_one hl hx
        rw [htr,mul_zero]
      _ = 0 := integral_zero _ _
  have h : (∫ x, (ρ x*g x)*g x ∂round n) = 0 :=
    (smooth_local_tensor_scalar_test hn pair hg zero_lt_one hl W).symm.trans h0
  have hI := (isotropic_round_stress hn).integrable ((pair.1.continuous.mul hg.continuous).mul hg.continuous)
  have hN : 0 ≤ᵐ[round n] fun x => (ρ x*g x)*g x := (round_support n).mono fun x hx => by
    have hρ := (pair.2.2.2 x hx).1
    change 0 ≤ (ρ x*g x)*g x
    rw [show ρ x*g x*g x = ρ x*(g x)^2 by ring]
    exact mul_nonneg hρ.le (sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hN hI).mp h,round_support n] with x hx hX
  change (ρ x*g x)*g x = 0 at hx
  change g x = 0
  rcases mul_eq_zero.mp hx with h' | h'
  · exact (mul_eq_zero.mp h').resolve_left (pair.2.2.2 x hX).1.ne'
  · exact h'

end YauGap.Geometry
