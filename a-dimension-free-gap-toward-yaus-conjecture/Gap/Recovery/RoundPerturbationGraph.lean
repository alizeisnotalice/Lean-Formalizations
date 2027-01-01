module

public import Gap.Recovery.RoundPerturbation
public import Gap.Recovery.RoundHeatBlocks
public import Gap.Recovery.RoundActualHeat
public import Gap.Endpoint.RoundHeatPrimitiveGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Metric Endpoint Moving Selection YauGap.Limit Heat
open scoped ContinuousMap

variable {n : ℕ}

theorem roundHeatL2Primitive_continuous_rep (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l)
    {f : Amb n → ℝ} (hf : Continuous f) :
    let F := (memLp_roundSupport (round_support n) hf).toLp f
    roundHeatL2Primitive hn hl F =ᵐ[round n] Endpoint.roundHeatPrimitive n l f := by
  let h := memLp_roundSupport (round_support n) hf
  let F := h.toLp f
  have hF : F =ᵐ[round n] f := h.coeFn_toLp
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hf.continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBound : ∀ᵐ x ∂round n, |F x| ≤ B := by
    filter_upwards [round_support n, hF] with x hx he
    have hx' : x ∈ sphere (0 : Amb n) (Real.sqrt n) := mem_sphere_zero_iff_norm.mpr hx
    rw [he, ← Real.norm_eq_abs]
    exact (hB₀ x hx').trans (le_max_left _ _)
  have hRep := roundHeatOperator_intervalIntegrable_ae hn (actual_heat_kernel hn)
    (actual_roundHeat_jointContinuous hn) F hB hBound (a := 0) (b := l) le_rfl hl
  change roundHeatL2Primitive hn hl F =ᵐ[round n] fun x => ∫ t in 0..l, heatApply (kernel n) t f x
  refine hRep.trans (Eventually.of_forall fun x => ?_)
  simp only [intervalIntegral.integral_of_le hl]
  apply integral_congr_ae
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
    congrFun (heatApply_congr_ae_of_ne_zero (kernel n) ht.1.ne' hF) x

/-- A continuous solution of the actual finite-time heat equation has
the true H² jet for its scaled Poisson equation. -/
theorem actual_round_perturbation_poisson (hn : 0 < n) {l s : ℝ}
    (hl : 0 ≤ l) (hs : 0 < s) (ρ V U : C(RoundSupport n, ℝ)) (κ : ℝ)
    (hFixed : U = roundWeightedPrimitive hn hl s ρ (V * (1 + κ • U))) :
    let K := V * (1 + κ • U)
    let f := roundExtension (ρ * K)
    let F := (memLp_roundSupport (round_support n) f.continuous).toLp f
    ∃ z : RoundDomain n, roundH2Value z =ᵐ[round n] roundExtension U ∧
      s • roundH2D n z = F - roundHeatL2At hn l F := by
  let K := V * (1 + κ • U)
  let f := roundExtension (ρ * K)
  let F := (memLp_roundSupport (round_support n) f.continuous).toLp f
  obtain ⟨v, hv, hD⟩ := exists_roundHeatL2Primitive_graph hn hl F
  let z := s⁻¹ • v
  refine ⟨z, ?_, ?_⟩
  · have hRep := roundHeatL2Primitive_continuous_rep hn hl f.continuous
    change roundH2Value (s⁻¹ • v) =ᵐ[round n] roundExtension U
    rw [map_smul, hv]
    filter_upwards [Lp.coeFn_smul s⁻¹ (roundHeatL2Primitive hn hl F), hRep, round_support n] with x hx hp hS
    rw [hx, Pi.smul_apply, hp, smul_eq_mul, roundExtension_on_sphere U hS]
    have he := DFunLike.congr_fun hFixed (⟨x,hS⟩ : RoundSupport n)
    exact he.symm
  · change s • roundH2D n (s⁻¹ • v) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hD]

end YauGap.Recovery
