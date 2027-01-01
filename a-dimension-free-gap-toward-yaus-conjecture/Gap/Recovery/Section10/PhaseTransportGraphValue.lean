module
public import Gap.Recovery.WeakPrimitiveAnnularJet

public import Gap.Recovery.WeakPrimitiveTrace
public import Gap.Recovery.WeakPotentialHeatBand
public import Gap.Recovery.RecoveryPrimitiveFamily

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

theorem phase_primitive_graph_difference_L2 (hn : 0 < n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (F : RoundL2 n) :
    roundH2Value (roundPrimitiveGraphMap hn (ha.trans hab) F-roundPrimitiveGraphMap hn ha F) =
      ∫ t in a..b,roundHeatL2At hn t F := by
  rw [map_sub,(roundPrimitiveGraphMap_spec hn (ha.trans hab) F).1,
    (roundPrimitiveGraphMap_spec hn ha F).1]
  change (∫ t in 0..b,roundHeatL2At hn t F)-(∫ t in 0..a,roundHeatL2At hn t F) = _
  have he := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_roundHeatL2At hn ha F)
    (roundHeatOperator_intervalIntegrable hn (actual_heat_kernel hn) F ha hab)
  rw [← he,add_sub_cancel_left]

theorem phase_primitive_graph_difference_value (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    let J := fun t (ht : 0 ≤ t) => roundPrimitiveGraphMap hn ht (hf.toLp f)
    ∃ Z:Amb n→ℝ,∃ hZ:ContDiff ℝ ∞ Z,
      J b (ha.le.trans hab)-J a ha.le=smoothRoundH2 (round n) (round_support n) Z hZ ∧
      (∀x,‖x‖=Real.sqrt n→Z x=∫ t in a..b,heatApply (kernel n) t f x) := by
  intro U
  let c := a/2
  have hc : 0 < c := by unfold c; positivity
  have hca : c < a := by unfold c; linarith only [ha]
  have ha' : 0 < a-c := sub_pos.mpr hca
  have hab' : a-c ≤ b-c := sub_le_sub_right hab c
  have hb' : 0 < b-c := ha'.trans_le hab'
  let f₀ := heatApply (kernel n) c f
  have hf₀ : ContDiff ℝ ∞ f₀ := round_heatApply_smooth_integrable hn hc (hf.integrable (by norm_num))
  let F := hf.toLp f
  let hf₀₂ : MemLp f₀ 2 (round n) := memLp_roundSupport (round_support n) hf₀.continuous
  let F₀ := hf₀₂.toLp f₀
  have hF₀ : roundHeatL2At hn c F = F₀ := Lp.ext ((roundHeatAt_ae_heatApply hn hc hf).trans hf₀₂.coeFn_toLp.symm)
  let A := recoveryHeatPrimitive hn f₀ (a-c)
  let B := recoveryHeatPrimitive hn f₀ (b-c)
  have hA := recoveryHeatPrimitive_smooth hn hf₀ (a-c)
  have hB := recoveryHeatPrimitive_smooth hn hf₀ (b-c)
  have hGA : roundPrimitiveGraphMap hn ha'.le F₀ = smoothRoundH2 (round n) (round_support n) A hA := by
    have he := roundPrimitiveGraphMap_smooth_rep hn (s := 1) ha'.le hf₀.continuous hA
      (fun x hx => by rw [inv_one,one_mul]; exact recoveryHeatPrimitive_value hn hf₀.continuous ha' hx)
    simpa only [inv_one,one_smul] using he
  have hGB : roundPrimitiveGraphMap hn hb'.le F₀ = smoothRoundH2 (round n) (round_support n) B hB := by
    have he := roundPrimitiveGraphMap_smooth_rep hn (s := 1) hb'.le hf₀.continuous hB
      (fun x hx => by rw [inv_one,one_mul]; exact recoveryHeatPrimitive_value hn hf₀.continuous hb' hx)
    simpa only [inv_one,one_smul] using he
  have hU : U b (ha.le.trans hab)-U a ha.le =
      roundPrimitiveGraphMap hn hb'.le F₀-roundPrimitiveGraphMap hn ha'.le F₀ := by
    apply roundH2Value_injective hn
    rw [phase_primitive_graph_difference_L2 hn ha.le hab F,
      phase_primitive_graph_difference_L2 hn ha'.le hab' F₀]
    have hShift := intervalIntegral.integral_comp_add_right (fun t => roundHeatL2At hn t F)
      (a := a-c) (b := b-c) c
    simp only [sub_add_cancel] at hShift
    rw [← hShift]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (a-c) (b-c) := by simpa only [uIcc_of_le hab'] using ht
    have ht₀ : 0 ≤ t := ha'.le.trans ht'.1
    change roundHeatL2At hn (t+c) F = roundHeatL2At hn t F₀
    rw [roundHeatL2At_comp_apply hn ht₀ hc.le,hF₀]
  let Z:=B-A
  have hZ:ContDiff ℝ ∞ Z:=hB.sub hA
  refine ⟨Z,hZ,?_,?_⟩
  · apply roundH2Value_injective hn
    rw [hU,hGB,hGA,map_sub]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (roundH2Value (smoothRoundH2 (round n) (round_support n) B hB))
      (roundH2Value (smoothRoundH2 (round n) (round_support n) A hA)),
      (memLp_roundSupport (round_support n) hB.continuous).coeFn_toLp,
      (memLp_roundSupport (round_support n) hA.continuous).coeFn_toLp,
      (memLp_roundSupport (round_support n) hZ.continuous).coeFn_toLp] with x hx hy hz hw
    change _ = (Z x) at hw
    rw [hx,Pi.sub_apply]
    change (roundH2Value (smoothRoundH2 (round n) (round_support n) B hB)) x=B x at hy
    change (roundH2Value (smoothRoundH2 (round n) (round_support n) A hA)) x=A x at hz
    change (roundH2Value (smoothRoundH2 (round n) (round_support n) Z hZ)) x=Z x at hw
    rw [hy,hz,hw]
    rfl
  · intro x hx
    change recoveryHeatPrimitive hn f₀ (b-c) x-recoveryHeatPrimitive hn f₀ (a-c) x = _
    rw [recoveryHeatPrimitive_value hn hf₀.continuous hb' hx,recoveryHeatPrimitive_value hn hf₀.continuous ha' hx]
    have h1:=intervalIntegrable_round_heat_apply hn ha'.le hf₀.continuous hx
    have h2:IntervalIntegrable (fun t=>heatApply (kernel n) t f₀ x) volume (a-c) (b-c):=
      (intervalIntegrable_round_heat_apply hn hb'.le hf₀.continuous hx).mono_set
        (by rw [uIcc_of_le hab',uIcc_of_le hb'.le];exact Icc_subset_Icc_left ha'.le)
    unfold Endpoint.roundHeatPrimitive
    rw [←intervalIntegral.integral_add_adjacent_intervals h1 h2,add_sub_cancel_left]
    have hShift := intervalIntegral.integral_comp_add_right (fun t => heatApply (kernel n) t f x) (a := a-c) (b := b-c) c
    simp only [sub_add_cancel] at hShift
    rw [←hShift]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':t∈Icc (a-c) (b-c):=by simpa only [uIcc_of_le hab'] using ht
    exact (round_heatApply_semigroup_L2 hn hc (ha'.trans_le ht'.1) hf hx).symm

end YauGap.Recovery
