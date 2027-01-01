module

public import Gap.Moving.RoundObstacle
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology NNReal

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smoothTransition_lipschitz :
    ∃ k : ℝ≥0, LipschitzWith k Real.smoothTransition := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := h.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (X := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  let k : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨k, lipschitzWith_of_nnNorm_deriv_le (h.differentiable (by simp)) fun t => ?_⟩
  change ‖deriv Real.smoothTransition t‖ ≤ max C 0
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · have hd : deriv Real.smoothTransition t = 0 := by
      by_cases hneg : t < 0
      · apply HasDerivAt.deriv
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        exact (eventually_lt_nhds hneg).mono fun x hx => Real.smoothTransition.zero_of_nonpos hx.le
      · have hbig : 1 < t := by
          have ht₀ : 0 ≤ t := le_of_not_gt hneg
          exact lt_of_not_ge (fun ht₁ => ht ⟨ht₀, ht₁⟩)
        apply HasDerivAt.deriv
        apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        exact (eventually_gt_nhds hbig).mono fun x hx => Real.smoothTransition.one_of_one_le hx.le
    rw [hd, norm_zero]
    exact le_max_right _ _

private theorem gradS_chain {ϕ : ℝ → ℝ} {f : Amb n → ℝ}
    (hϕ : Differentiable ℝ ϕ) (hf : Differentiable ℝ f) (x : Amb n) :
    gradS (ϕ ∘ f) x = deriv ϕ (f x) • gradS f x := by
  unfold gradS gradient
  rw [((hϕ (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv, map_smul, map_smul]

private theorem compare_smooth (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) {k : ℝ≥0} (hk : LipschitzWith k Real.smoothTransition)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    let v := weightedH2Value p u
    let t := hk.compLp Real.smoothTransition.zero v
    ⟪t, v⟫_ℝ ≤ ⟪t, obstacleZ p h s ε u⟫_ℝ := by
  dsimp only
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let v := weightedH2Value p u
  let X := weightedH2X p h.1.continuous s u
  let t := hk.compLp Real.smoothTransition.zero v
  let ϕ := Real.smoothTransition
  change ⟪t, v⟫_ℝ ≤ ⟪t, v + ε • X⟫_ℝ
  rw [inner_add_right, real_inner_smul_right, le_add_iff_nonneg_right]
  apply mul_nonneg hε
  have hval : t =ᵐ[weighted ρ] fun x => ϕ (f x) := by
    apply (hk.coeFn_compLp Real.smoothTransition.zero v).trans
    exact (weightedH2Value_smooth_ae p hf).mono fun x hx => congrArg ϕ hx
  have hX : ⟪t, X⟫_ℝ = ∫ x, ϕ (f x) * Xop s ρ f x ∂weighted ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hval, weightedH2X_smooth_ae p h.1.continuous s hf]
      with x hx hy
    rw [hx, show X x = Xop s ρ f x from hy]
    exact mul_comm _ _
  have hG : (∫ x, ϕ (f x) * Xop s ρ f x ∂weighted ρ) =
      s * ∫ x, ⟪gradS f x, gradS (ϕ ∘ f) x⟫_ℝ ∂round n := by
    have hφf : ContDiff ℝ ∞ (ϕ ∘ f) := Real.smoothTransition.contDiff.comp hf
    rw [round_green hn hf hφf, weighted_integral_eq_mul h, ← integral_neg, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ρ x * (ϕ (f x) * Xop s ρ f x) = s * -(ϕ (f x) * lapS f x)
    unfold Xop
    have hr : ρ x ≠ 0 := (h.2.2.2 x hx).1.ne'
    field_simp
  rw [hX, hG]
  apply mul_nonneg hs
  apply integral_nonneg
  intro x
  change 0 ≤ ⟪gradS f x, gradS (Real.smoothTransition ∘ f) x⟫_ℝ
  have hφsmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [gradS_chain (hφsmooth.differentiable (by simp))
    (hf.differentiable (by simp)), real_inner_smul_right]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg real_inner_self_nonneg

/-- The order estimate for the actual upper obstacle follows by passing a
smooth nonnegative truncation through the closed second-order graph. -/
theorem obstacleZ_nonpos_implies_value_nonpos (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    {u : RoundDomain n} (hu : ∀ᵐ x ∂weighted ρ, obstacleZ p h s ε u x ≤ 0) :
    ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ 0 := by
  obtain ⟨k, hk⟩ := smoothTransition_lipschitz
  let T (v : RoundDomain n) := hk.compLp Real.smoothTransition.zero (weightedH2Value p v)
  have hT : Continuous T :=
    (hk.continuous_compLp Real.smoothTransition.zero).comp (weightedH2Value p).continuous
  let S : Set (RoundDomain n) := {v |
    ⟪T v, weightedH2Value p v⟫_ℝ ≤ ⟪T v, obstacleZ p h s ε v⟫_ℝ}
  have hS : IsClosed S := isClosed_le
    (hT.inner (weightedH2Value p).continuous) (hT.inner (obstacleZ p h s ε).continuous)
  have huS : u ∈ S := closure_minimal (by
    rintro _ ⟨f, rfl⟩
    exact compare_smooth hn p h hs hε hk (SmoothSphereTests.smooth f))
    hS (smoothRoundH2_denseRange (round_support n) u)
  have hT_ae := hk.coeFn_compLp Real.smoothTransition.zero (weightedH2Value p u)
  have hnonpos : ⟪T u, obstacleZ p h s ε u⟫_ℝ ≤ 0 := by
    rw [L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [hT_ae, hu] with x hx hy
    change obstacleZ p h s ε u x * T u x ≤ 0
    rw [show T u x = Real.smoothTransition (weightedH2Value p u x) from hx]
    exact mul_nonpos_of_nonpos_of_nonneg hy (Real.smoothTransition.nonneg _)
  have hz : (∫ x, ⟪T u x, weightedH2Value p u x⟫_ℝ ∂weighted ρ) ≤ 0 :=
    huS.trans hnonpos
  have hp : ∀ᵐ x ∂weighted ρ, 0 ≤ ⟪T u x, weightedH2Value p u x⟫_ℝ := by
    filter_upwards [hT_ae] with x hx
    change 0 ≤ weightedH2Value p u x * T u x
    rw [show T u x = Real.smoothTransition (weightedH2Value p u x) from hx]
    rcases le_or_gt 0 (weightedH2Value p u x) with hpos | hneg
    · exact mul_nonneg hpos (Real.smoothTransition.nonneg _)
    · rw [Real.smoothTransition.zero_of_nonpos hneg.le, mul_zero]
  have hzero := ((integral_eq_zero_iff_of_nonneg_ae hp (L2.integrable_inner _ _)).mp
    (le_antisymm hz (integral_nonneg_of_ae hp)))
  filter_upwards [hzero, hT_ae] with x hx hy
  change weightedH2Value p u x * T u x = 0 at hx
  rw [show T u x = Real.smoothTransition (weightedH2Value p u x) from hy] at hx
  by_contra! hpos
  exact (mul_pos hpos (Real.smoothTransition.pos_of_pos hpos)).ne' hx

end YauGap.Moving
