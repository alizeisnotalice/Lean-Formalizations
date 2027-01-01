module

public import Gap.Moving.WeakCutoffHeatTransport
public import Gap.Angular.WeakHOneProduct
public import Gap.Recovery.RoundHeatHOneConvergence

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 900000 in
/-- Stationary Killing integration by parts extends to the actual
closed first-order graph by two fixed square-integrable probes. -/
theorem weak_volume_Killing_IBP {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) {F : Amb n → ℝ} {G : Amb n → Amb n} (hF : VolumeHOne F G)
    (a b : Amb n) {k : Amb n → ℝ} (hk : ContDiff ℝ ∞ k) :
    (∫ y,F y*fderiv ℝ k y (A y (planeKilling a b y)) ∂weighted ρ) =
      -(∫ y,k y*⟪G y,A y (planeKilling a b y)⟫_ℝ ∂weighted ρ) := by
  let μ := round n
  let τ := weighted ρ
  let Y y := A y (planeKilling a b y)
  let J y := fderiv ℝ k y (Y y)
  let f y := ρ y*J y
  let g y := (ρ y*k y) • Y y
  have hY : Continuous Y := pair.2.1.continuous.clm_apply (planeKilling a b).continuous
  have hJ : Continuous J := (hk.continuous_fderiv (by simp)).clm_apply hY
  have hf : MemLp f 2 μ := memLp_roundSupport (round_support n) (pair.1.continuous.mul hJ)
  have hg : MemLp g 2 μ := memLp_roundSupport (round_support n)
    ((pair.1.continuous.mul hk.continuous).smul hY)
  let f₂ := hf.toLp f
  let g₂ := hg.toLp g
  obtain ⟨hF₂,hG₂,U,hU,hVal,hGrad⟩ := hF
  have hu (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  have hdu (j : ℕ) : MemLp (gradS (U j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hVal' : Tendsto (fun j => ∫ y,‖U j y-F y‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hVal
  have hv := tendsto_toLp_of_norm_sq_difference hu hF₂ hVal'
  have hd := tendsto_toLp_of_norm_sq_difference hdu hG₂ hGrad
  have hv' := ((continuous_id.inner continuous_const
    : Continuous (fun w : Lp ℝ 2 μ => ⟪w,f₂⟫_ℝ)).tendsto _).comp hv
  have hd' := (((continuous_id.inner continuous_const
    : Continuous (fun w : Lp (Amb n) 2 μ => ⟪w,g₂⟫_ℝ)).neg).tendsto _).comp hd
  have val (u : Amb n → ℝ) (hu : MemLp u 2 μ) :
      ⟪hu.toLp u,f₂⟫_ℝ = ∫ y,u y*J y ∂τ := by
    rw [L2.inner_def,weighted_integral_eq_mul pair]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hf.coeFn_toLp] with y hy hz
    rw [hy,show f₂ y = f y from hz]
    dsimp only [f]
    rw [Real.inner_apply]
    ring
  have grad (z : Amb n → Amb n) (hz : MemLp z 2 μ) :
      ⟪hz.toLp z,g₂⟫_ℝ = ∫ y,k y*⟪z y,Y y⟫_ℝ ∂τ := by
    rw [L2.inner_def,weighted_integral_eq_mul pair]
    apply integral_congr_ae
    filter_upwards [hz.coeFn_toLp,hg.coeFn_toLp] with y hy hgy
    rw [hy,show g₂ y = g y from hgy]
    dsimp only [g]
    rw [real_inner_smul_right]
    ring
  have eqSmooth (j : ℕ) : ⟪(hu j).toLp (U j),f₂⟫_ℝ = -⟪(hdu j).toLp (gradS (U j)),g₂⟫_ℝ := by
    rw [val,grad]
    have hUi := pair.2.2.1.integrable ((hU j).continuous.mul hJ)
    have hKi := pair.2.2.1.integrable
      (hk.continuous.mul (((hU j).continuous_fderiv (by simp)).clm_apply hY))
    rw [stationary_Killing_IBP pair.2.2.1 a b (hU j) hk hKi hUi]
    congr 1
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with y hy
    have hTan : ⟪y,Y y⟫_ℝ = 0 := by
      change ⟪y,A y (planeKilling a b y)⟫_ℝ = 0
      rw [← hy.2.1,hy.1,inner_zero_left]
    congr 1
    change fderiv ℝ (U j) y (Y y) = ⟪gradS (U j) y,Y y⟫_ℝ
    exact (YauGap.Heat.inner_gradS_tangent hTan).symm.trans (real_inner_comm _ _)
  have he := tendsto_nhds_unique hv' (hd'.congr fun j => (eqSmooth j).symm)
  change ⟪hF₂.toLp F,f₂⟫_ℝ = -⟪hG₂.toLp G,g₂⟫_ℝ at he
  rwa [val,grad] at he

end YauGap.Geometry
