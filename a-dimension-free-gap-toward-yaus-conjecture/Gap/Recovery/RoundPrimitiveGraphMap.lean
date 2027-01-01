module

public import Gap.Recovery.RoundPerturbationGraph
public import Gap.Recovery.AnnulusWeakConvergence
public import Gap.Angular.SobolevMultiplierLimit
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

def roundPrimitiveGraphMap (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) :
    RoundL2 n →L[ℝ] RoundDomain n :=
  let T := shiftedRoundLoad (n := n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let J := roundHeatL2Primitive hn hl
  let P := roundHeatL2At hn l
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  S.symm.toContinuousLinearMap.comp (J + (ContinuousLinearMap.id ℝ (RoundL2 n)-P))

theorem roundPrimitiveGraphMap_spec (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) (f : RoundL2 n) :
    roundH2Value (roundPrimitiveGraphMap hn hl f) = roundHeatL2Primitive hn hl f ∧
      roundH2D n (roundPrimitiveGraphMap hn hl f) = f-roundHeatL2At hn l f := by
  let J := roundHeatL2Primitive hn hl
  let P := roundHeatL2At hn l
  let T := shiftedRoundLoad (n := n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  obtain ⟨u,hu,hd⟩ := exists_roundHeatL2Primitive_graph hn hl f
  have he : T u = J f+(f-P f) := by
    simp [T,shiftedRoundLoad,hu,hd,J,P]
  have hEq : roundPrimitiveGraphMap hn hl f = u := by
    change S.symm (J f + (f-P f)) = u
    rw [← he]
    exact S.symm_apply_apply u
  rw [hEq]
  exact ⟨hu,hd⟩

theorem roundPrimitiveGraphMap_smooth_rep (hn : 0 < n) {l s : ℝ} (hl : 0 ≤ l)
    {f U : Amb n → ℝ} (hf : Continuous f) (hU : ContDiff ℝ ∞ U)
    (hRep : ∀ x, ‖x‖ = Real.sqrt n → U x = s⁻¹*Endpoint.roundHeatPrimitive n l f x) :
    let F := (memLp_roundSupport (round_support n) hf).toLp f
    s⁻¹ • roundPrimitiveGraphMap hn hl F = smoothRoundH2 (round n) (round_support n) U hU := by
  intro F
  let Q := roundPrimitiveGraphMap hn hl F
  let z := smoothRoundH2 (round n) (round_support n) U hU
  apply roundH2Value_injective hn
  rw [map_smul,(roundPrimitiveGraphMap_spec hn hl F).1]
  apply Lp.ext
  have he := roundHeatL2Primitive_continuous_rep hn hl hf
  have hz : roundH2Value z =ᵐ[round n] U :=
    (memLp_roundSupport (round_support n) hU.continuous).coeFn_toLp
  filter_upwards [Lp.coeFn_smul s⁻¹ (roundHeatL2Primitive hn hl F),he,hz,round_support n]
    with x hx hj hZ hx'
  rw [hx,Pi.smul_apply,hj,hZ,hRep x hx']
  rfl

theorem weak_stress_gradient_pair_convergence {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ)
    {F G : ℕ → Amb n → Amb n} {f g : Amb n → Amb n}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (hG : ∀ j, MemLp (G j) 2 (round n)) (hg : MemLp g 2 (round n))
    (hFl : Tendsto (fun j => ∫ x, ‖F j x-f x‖^2 ∂round n) atTop (𝓝 0))
    (hGl : Tendsto (fun j => ∫ x, ‖G j x-g x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x,⟪A x (F j x),G j x⟫_ℝ ∂weighted ρ) atTop
      (𝓝 (∫ x,⟪A x (f x),g x⟫_ℝ ∂weighted ρ)) := by
  let μ := weighted ρ
  let : IsProbabilityMeasure μ := h.2.2.1.1
  let hF' (j : ℕ) := (hF j).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  let hG' (j : ℕ) := (hG j).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  let hf' := hf.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  let hg' := hg.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hFl' := sq_integral_tendsto_weighted D hF hf hFl
  have hGl' := sq_integral_tendsto_weighted D hG hg hGl
  have hLf := tendsto_toLp_of_norm_sq_difference hF' hf' hFl'
  have hLg := tendsto_toLp_of_norm_sq_difference hG' hg' hGl'
  let hA := h.2.1.continuous.aestronglyMeasurable (μ := μ)
  have hAb : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1 := h.2.2.1.2.2.2.1.mono (fun _ hx => Smoothing.admissible_norm_le hx)
  let T := lpFiber A hA 1 hAb
  have hTc : ContinuousAt T (hf'.toLp f) := T.continuous.continuousAt
  have hL := (hTc.tendsto.comp hLf).inner (𝕜 := ℝ) hLg
  have hP {u w : Amb n → Amb n} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
      ⟪T (hu.toLp u),hw.toLp w⟫_ℝ = ∫ x,⟪A x (u x),w x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [lpFiber_ae A hA 1 hAb (hu.toLp u),hu.coeFn_toLp,hw.coeFn_toLp]
      with x hx hy hz
    change ⟪T (hu.toLp u) x,hw.toLp w x⟫_ℝ = _
    rw [hx,hy,hz]
  simpa only [Function.comp_apply,hP] using hL

end YauGap.Recovery
