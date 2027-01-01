module
public import Gap.Recovery.Section10.ActualPhaseP30ScaleCutoff
public import Gap.Endpoint.PairedObstacleForm
public import Gap.Moving.ObstacleLinkedBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 1200000 in
theorem selected_phase_P30_majorant_energy (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
    (p:∀k,RoundDensityBounds (I k).ρ):
    ∃ C≥0,∀ᶠ k in atTop,
      let M:=recoverySelectedMajorant I r p k
      let g:Amb (I k).dim→Amb (I k).dim:=roundH2Gradient M
      (∫⁻x,ENNReal.ofReal ⟪(I k).A x (g x),g x⟫_ℝ∂weighted (I k).ρ)≤ENNReal.ofReal C:=by
  obtain ⟨A,hA,h⟩:=selected_clipping_majorant I r p
  refine ⟨A^2,sq_nonneg _,?_⟩
  filter_upwards [h] with k hk
  intro M g
  have hn:0<(I k).dim:=zero_lt_two.trans_le (I k).dim_ge
  have hclip:graphClipNorm (p k) (I k).pair (r.s k) M≤A:=hk.1
  have hN:0≤graphClipNorm (p k) (I k).pair (r.s k) M:=Real.sqrt_nonneg _
  have hE:=pow_le_pow_left₀ hN hclip 2
  rw [graphClipNorm_square hn (p k) (I k).pair (r.scale_pos k).le] at hE
  unfold physicalGraphEnergy at hE
  rw [graph_stress_energy_identity hn (p k) (I k).pair] at hE
  have hG:MemLp g 2 (weighted (I k).ρ):=
    ((Lp.memLp (roundH2Gradient M)).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  rw [←ofReal_integral_eq_lintegral_ofReal
    (weak_stress_energy_integrable (I k).pair hG)
    ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hE,sq_nonneg ‖weightedH2Value (p k) M‖,
    mul_nonneg (r.scale_pos k).le (sq_nonneg ‖roundH2Gradient M‖)]
end YauGap.Recovery
