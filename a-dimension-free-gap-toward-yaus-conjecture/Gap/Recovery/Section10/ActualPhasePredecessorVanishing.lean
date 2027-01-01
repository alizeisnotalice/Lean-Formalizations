module
public import Gap.Recovery.Section10.ActualPhasePredecessorCosts
public import Gap.Recovery.ActualRecoverySelectedTail
public import Gap.Core.Transfer.Young

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Original normalized corrected and normal charge global energies of
r.y→r.a separately vanish, on true selected sequence. -/
theorem phase_predecessor_global_vanish (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B):
    Tendsto (fun k=>ENNReal.ofReal ((r.s k)⁻¹)*(∫⁻x,ENNReal.ofReal (hsSq
      (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x))∂round (I k).dim)) atTop (𝓝 0)∧
    Tendsto (fun k=>ENNReal.ofReal ((r.s k)⁻¹)*(∫⁻x,ENNReal.ofReal (((I k).ρ x*r.a k x)^2*
      (1-hsSq (complement (I k).A x)))∂round (I k).dim)) atTop (𝓝 0):=by
  let Z k:=(r.s k)⁻¹*(∫x,hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x)∂round (I k).dim)
  let D k:=(r.s k)⁻¹*normalDefect (I k).ρ (I k).A (r.a k)
  have hZ₀(k:ℕ):0≤Z k:=mul_nonneg (inv_nonneg.mpr (r.scale_pos k).le) (integral_nonneg fun _=>sq_nonneg _)
  have hD₀(k:ℕ):0≤D k:=mul_nonneg (inv_nonneg.mpr (r.scale_pos k).le) (normalDefect_nonneg (zero_lt_two.trans_le (I k).dim_ge) (I k).pair (r.a k))
  have hJ: Tendsto (fun k=>Z k+D k) atTop (𝓝 0):=by
    convert (selected_response_corrected_tendsto I r).1 using 1
    funext k
    dsimp [Z,D];rw [div_eq_mul_inv];ring
  have hZ:Tendsto Z atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ hZ₀ fun k=>le_add_of_nonneg_right (hD₀ k)
  have hD:Tendsto D atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ hD₀ fun k=>le_add_of_nonneg_left (hZ₀ k)
  have hZE(k:ℕ):ENNReal.ofReal ((r.s k)⁻¹)*(∫⁻x,ENNReal.ofReal (hsSq
      (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x))∂round (I k).dim)=ENNReal.ofReal (Z k):=by
    have hC:=Transfer.cont_tensE (Transfer.cont_corr (s:=r.s k) (I k).pair (r.smooth k).1 (r.smooth k).2.1)
    rw [←ofReal_integral_eq_lintegral_ofReal (round_integrable_of_continuous hC) (Eventually.of_forall fun _=>sq_nonneg _),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr (r.scale_pos k).le)]
  have hDE(k:ℕ):ENNReal.ofReal ((r.s k)⁻¹)*(∫⁻x,ENNReal.ofReal (((I k).ρ x*r.a k x)^2*
      (1-hsSq (complement (I k).A x)))∂round (I k).dim)=ENNReal.ofReal (D k):=by
    have hC:Continuous (fun x=>(((I k).ρ x*r.a k x)^2*(1-hsSq (complement (I k).A x)))):=
      (((I k).pair.1.continuous.mul (r.smooth k).2.1.continuous).pow 2).mul
        (continuous_const.sub (((tensorCoordinatesCLM (I k).dim).continuous.comp
          (continuous_proj.sub (I k).pair.2.1.continuous)).norm.pow 2))
    have hNon:∀ᵐx∂round (I k).dim,0≤((I k).ρ x*r.a k x)^2*(1-hsSq (complement (I k).A x)):=
      (round_support (I k).dim).mono fun x hx=>mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        (complement_hsSq_le_one (zero_lt_two.trans_le (I k).dim_ge) hx ((I k).pair.2.2.2 x hx).2.1))
    rw [←ofReal_integral_eq_lintegral_ofReal (round_integrable_of_continuous hC) hNon,
      ←ENNReal.ofReal_mul (inv_nonneg.mpr (r.scale_pos k).le)]
    rfl
  constructor
  · simp_rw [hZE]
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hZ
  · simp_rw [hDE]
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hD

end YauGap.Recovery
