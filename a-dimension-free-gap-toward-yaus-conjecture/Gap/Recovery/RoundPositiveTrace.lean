module

public import Gap.Recovery.RoundTraceTest
public import Gap.Recovery.HeatLaplace
public import Gap.Geometry.RoundGreen
public import Gap.Moving.SobolevGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Metric Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

theorem round_integrable_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Amb n → E} (hf : Continuous f) : Integrable f (round n) := by
  have hs : ∀ᵐ x ∂round n, x ∈ sphere (0 : Amb n) (Real.sqrt n) := by
    simpa only [mem_sphere, dist_zero_right] using round_support n
  have hi := hf.continuousOn.integrableOn_compact (μ := round n)
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- The positive trace inequality on the actual sphere once a bounded
positive shifted-Poisson solution has been constructed. -/
theorem round_positive_trace_of_poisson {n : ℕ} (f u Y : Amb n → ℝ) (a B : ℝ)
    (hf : Continuous f) (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y)
    (hfPos : ∀ᵐ x ∂round n, 0 ≤ f x)
    (huPos : ∀ᵐ x ∂round n, 0 ≤ u x ∧ u x ≤ B)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hPDE : ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, f x * φ x ∂round n) =
      (∫ x, a * u x * φ x + ⟪gradS u x, gradS φ x⟫_ℝ ∂round n)) :
    (∫ x, f x * Y x ^ 2 ∂round n) ≤
      B * ∫ x, a * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  refine positiveTrace_from_green (round n) f u Y (gradS u) (gradS Y) a B hfPos huPos ha hB
    (round_integrable_of_continuous (hf.mul (hY.continuous.pow 2))) ?_ ?_ ?_ ?_
  · exact round_integrable_of_continuous (((hY.continuous.pow 2).const_mul a).add
      ((Geometry.contDiff_gradS hY).continuous.norm.pow 2))
  all_goals
    intro ε hε
    have hs := roundTraceTest_contDiff hu hY hε
    have hValueAE : (fun x => roundTraceTest u Y ε x) =ᵐ[round n]
        fun x => Y x ^ 2 / (u x + ε) := huPos.mono fun x hx => by
      have hx' : -(ε / 4) ≤ u x := by linarith [hx.1]
      simp [roundTraceTest, traceReciprocal_eq hε hx', div_eq_mul_inv]
    have hEnergyAE : (fun x => a * u x * roundTraceTest u Y ε x +
        ⟪gradS u x, gradS (roundTraceTest u Y ε) x⟫_ℝ) =ᵐ[round n]
        fun x => a * u x * (Y x ^ 2 / (u x + ε)) +
          2 * (Y x / (u x + ε)) * ⟪gradS Y x, gradS u x⟫_ℝ -
          (Y x / (u x + ε)) ^ 2 * ‖gradS u x‖ ^ 2 := by
      filter_upwards [huPos, hValueAE] with x hx hv
      rw [hv, gradS_roundTraceTest u Y ε x (hu.differentiable (by simp) x)
        (hY.differentiable (by simp) x) hx.1 hε, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm (gradS u x) (gradS Y x),
        real_inner_self_eq_norm_sq]
      ring
    have hForceAE : (fun x => f x * roundTraceTest u Y ε x) =ᵐ[round n]
        fun x => f x * (Y x ^ 2 / (u x + ε)) :=
      hValueAE.mono fun x hx => congrArg (f x * ·) hx
  · exact (round_integrable_of_continuous (hf.mul hs.continuous)).congr hForceAE
  · exact (round_integrable_of_continuous ((((hu.continuous.const_mul a).mul hs.continuous).add
      ((Geometry.contDiff_gradS hu).continuous.inner (Geometry.contDiff_gradS hs).continuous)))).congr
      hEnergyAE
  · rw [← integral_congr_ae hForceAE, ← integral_congr_ae hEnergyAE]
    exact hPDE _ hs

/-- Classical shifted-Poisson version of the round trace estimate. -/
theorem round_positive_trace_of_shiftedEquation {n : ℕ} (hn : 0 < n)
    (f u Y : Amb n → ℝ) (a B : ℝ)
    (hf : Continuous f) (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y)
    (hfPos : ∀ᵐ x ∂round n, 0 ≤ f x)
    (huPos : ∀ᵐ x ∂round n, 0 ≤ u x ∧ u x ≤ B)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hEquation : ∀ᵐ x ∂round n, f x = a * u x - lapS u x) :
    (∫ x, f x * Y x ^ 2 ∂round n) ≤
      B * ∫ x, a * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  apply round_positive_trace_of_poisson f u Y a B hf hu hY hfPos huPos ha hB
  intro φ hφ
  have hMass : Integrable (fun x => a * u x * φ x) (round n) :=
    round_integrable_of_continuous ((hu.continuous.const_mul a).mul hφ.continuous)
  have hForce : Integrable (fun x => f x * φ x) (round n) :=
    round_integrable_of_continuous (hf.mul hφ.continuous)
  have hGrad : Integrable (fun x => ⟪gradS u x, gradS φ x⟫_ℝ) (round n) :=
    round_integrable_of_continuous
    ((Geometry.contDiff_gradS hu).continuous.inner (Geometry.contDiff_gradS hφ).continuous)
  have heq : (fun x => a * u x * φ x - f x * φ x) =ᵐ[round n]
      fun x => φ x * lapS u x := hEquation.mono fun x hx => by
    change a * u x * φ x - f x * φ x = φ x * lapS u x
    rw [hx]
    ring
  have hLap := integral_congr_ae heq
  rw [integral_sub hMass hForce] at hLap
  rw [integral_add hMass hGrad, Geometry.round_green hn hu hφ, ← hLap]
  ring

/-- Positive single-time trace estimate on the round sphere, with the
heat-resolvent realization and its first-block bound given explicitly.
Once the resolvent is identified, its elliptic trace argument uses no
dimension-dependent estimate. -/
theorem round_positive_trace_of_heatBlocks {n : ℕ} (hn : 0 < n)
    (ρ V u Y : Amb n → ℝ) (g : Amb n → ℝ → ℝ) (l B : ℝ)
    (hl : 0 < l) (hB : 0 ≤ B)
    (hρ : Continuous ρ) (hV : Continuous V) (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y)
    (hρPos : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hVPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hEquation : ∀ᵐ x ∂round n, ρ x * V x = l⁻¹ * u x - lapS u x)
    (hHeat : ∀ᵐ x ∂round n, (∀ r > 0, 0 ≤ g x r) ∧
      (∀ k, IntegrableOn (g x) (heatBlock l k)) ∧
      IntegrableOn (fun r => Real.exp (-r / l) * g x r) (Set.Ioi 0) ∧
      (∀ k, (∫ r in heatBlock l k, g x r) ≤ B) ∧
      u x = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r / l) * g x r) :
    (∫ x, Y x ^ 2 * V x ∂weighted ρ) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  have hFPos : ∀ᵐ x ∂round n, 0 ≤ ρ x * V x :=
    (hρPos.and hVPos).mono fun x hx => mul_nonneg hx.1 hx.2
  have hBound : ∀ᵐ x ∂round n, 0 ≤ u x ∧ u x ≤ B / (1 - Real.exp (-1)) := by
    filter_upwards [hHeat] with x hx
    obtain ⟨hPos, hInt, hDamp, hBlocks, hRep⟩ := hx
    rw [hRep]
    exact ⟨setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (Real.exp_nonneg _) (hPos r hr)),
      heatLaplace_le_of_blocks l B hl (g x) hPos hInt hDamp hBlocks⟩
  have hExponential : Real.exp (-1) ≤ 1 := (Real.exp_le_one_iff.mpr (by norm_num))
  have hRet := round_positive_trace_of_shiftedEquation hn (fun x => ρ x * V x) u Y l⁻¹ _
    (hρ.mul hV) hu hY hFPos hBound (inv_nonneg.mpr hl.le)
    (div_nonneg hB (sub_nonneg.mpr hExponential)) hEquation
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (ENNReal.ofReal (ρ x)).toReal • (Y x ^ 2 * V x)) =ᵐ[round n]
      fun x => (ρ x * V x) * Y x ^ 2 := hρPos.mono fun x hx => by
    change (ENNReal.ofReal (ρ x)).toReal * (Y x ^ 2 * V x) = _
    rw [ENNReal.toReal_ofReal hx]
    ring
  rw [integral_congr_ae heq]
  exact hRet

/-- Extension of the trace bound to an L² source by regularizing the
positive shifted equation without increasing the potential bound. The
test stays fixed on the original physical round sphere throughout. -/
theorem round_positive_trace_of_shiftedApproximation {n : ℕ} (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) (Y : Amb n → ℝ) (a B : ℝ)
    (hY : ContDiff ℝ ∞ Y) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (F U : ℕ → Amb n → ℝ)
    (hF : ∀ k, Continuous (F k)) (hU : ∀ k, ContDiff ℝ ∞ (U k))
    (hFPos : ∀ k, ∀ᵐ x ∂round n, 0 ≤ F k x)
    (hUBound : ∀ k, ∀ᵐ x ∂round n, 0 ≤ U k x ∧ U k x ≤ B)
    (hEquation : ∀ k, ∀ᵐ x ∂round n, F k x = a * U k x - lapS (U k) x)
    (hConv : Tendsto (fun k => (Moving.memLp_roundSupport (round_support n) (hF k)).toLp (F k))
      atTop (𝓝 f)) :
    (∫ x, f x * Y x ^ 2 ∂round n) ≤
      B * ∫ x, a * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  let g := (Moving.memLp_roundSupport (round_support n) (hY.continuous.pow 2)).toLp
    (fun x => Y x ^ 2)
  have hG : g =ᵐ[round n] fun x => Y x ^ 2 := MemLp.coeFn_toLp _
  have hMoment (u : Lp ℝ 2 (round n)) : ⟪g, u⟫_ℝ =
      ∫ x, u x * Y x ^ 2 ∂round n := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact hG.mono fun x hx => by
      change u x * g x = u x * Y x ^ 2
      rw [hx]
  rw [← hMoment f]
  apply le_of_tendsto_of_tendsto' ((innerSL ℝ g).continuous.continuousAt.tendsto.comp hConv)
    tendsto_const_nhds
  intro k
  change innerSL ℝ g ((Moving.memLp_roundSupport (round_support n) (hF k)).toLp (F k)) ≤ _
  rw [show innerSL ℝ g ((Moving.memLp_roundSupport (round_support n) (hF k)).toLp (F k)) =
      ∫ x, F k x * Y x ^ 2 ∂round n by
    rw [show innerSL ℝ g ((Moving.memLp_roundSupport (round_support n) (hF k)).toLp (F k)) =
      ⟪g, (Moving.memLp_roundSupport (round_support n) (hF k)).toLp (F k)⟫_ℝ from rfl, hMoment]
    apply integral_congr_ae
    exact ((Moving.memLp_roundSupport (round_support n) (hF k)).coeFn_toLp).mono
      fun x hx => congrArg (· * Y x ^ 2) hx]
  exact round_positive_trace_of_shiftedEquation hn (F k) (U k) Y a B (hF k) (hU k) hY
    (hFPos k) (hUBound k) ha hB (hEquation k)

end YauGap.Recovery
