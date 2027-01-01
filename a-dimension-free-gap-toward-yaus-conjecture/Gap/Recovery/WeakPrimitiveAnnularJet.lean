module

public import Gap.Recovery.WeakPrimitiveTrace
public import Gap.Recovery.WeakPotentialHeatBand
public import Gap.Recovery.RecoveryPrimitiveFamily

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

theorem roundPrimitiveGraphMap_initial (hn : 0 < n) (f : RoundL2 n) :
    Tendsto (fun t : ℝ => roundPrimitiveGraphMap hn (le_max_left 0 t) f) (𝓝[>] 0) (𝓝 0) := by
  let T := shiftedRoundLoad (n := n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  let J := fun t : ℝ => roundHeatL2Primitive hn (le_max_left 0 t) f
  have hJb (t : ℝ) : ‖J t‖ ≤ max 0 t * ‖f‖ := by
    change ‖∫ r in 0..max 0 t,roundHeatL2At hn r f‖ ≤ _
    simpa only [sub_zero,abs_of_nonneg (le_max_left 0 t),mul_comm ‖f‖] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := max 0 t)
        (fun r _ => roundHeatOperator_norm_apply_le (actual_heat_kernel hn) r f)
  have hMax : Continuous (fun t : ℝ => max (0:ℝ) t) := continuous_const.max continuous_id
  have hMax₀ : Tendsto (fun t : ℝ => max 0 t) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using (hMax.continuousAt (x := 0)).tendsto
  have hJ : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hMax₀.mul_const ‖f‖
    simp only [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.mono_left nhdsWithin_le_nhds) (fun _ => norm_nonneg _) hJb
  have hP : Tendsto (fun t => roundHeatL2At hn (max 0 t) f) (𝓝[>] (0:ℝ))
      (𝓝 (roundHeatL2At hn 0 f)) := by
    have h := (roundHeatL2At_continuous hn f).continuousAt (x := (0:ℝ))
    have he := h.tendsto.comp hMax₀
    simpa only [Function.comp_def,max_self] using he.mono_left nhdsWithin_le_nhds
  have hP₀ : roundHeatL2At hn 0 f = f := by simp [roundHeatL2At,roundHeatOperator]
  have he := hJ.add ((tendsto_const_nhds (x := f)).sub hP)
  rw [hP₀,sub_self,add_zero] at he
  have he' := (S.symm.continuous.tendsto 0).comp he
  have hEq : (fun t : ℝ => roundPrimitiveGraphMap hn (le_max_left 0 t) f) =
      fun t => S.symm (J t+(f-roundHeatL2At hn (max 0 t) f)) := by
    funext t
    rfl
  rw [hEq]
  simpa only [Function.comp_def,map_zero] using he'

private theorem roundPrimitiveGraphMap_difference_value (hn : 0 < n)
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

/-- The actual weak H² increment on any positive time annulus has the
literal spatial derivative computed by the physical kernel integral. -/
theorem roundPrimitiveGraphMap_gradient_difference (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    let J := fun t (ht : 0 ≤ t) => roundPrimitiveGraphMap hn ht (hf.toLp f)
    roundH2Gradient (J b (ha.le.trans hab)-J a ha.le) =ᵐ[round n]
      gradS (fun y => ∫ t in a..b,heatApply (kernel n) t f y) := by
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
    rw [roundPrimitiveGraphMap_difference_value hn ha.le hab F,
      roundPrimitiveGraphMap_difference_value hn ha'.le hab' F₀]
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
  rw [hU,hGB,hGA,map_sub]
  have hARep : roundH2Gradient (smoothRoundH2 (round n) (round_support n) A hA) =ᵐ[round n] gradS A :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hA).continuous).coeFn_toLp
  have hBRep : roundH2Gradient (smoothRoundH2 (round n) (round_support n) B hB) =ᵐ[round n] gradS B :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hB).continuous).coeFn_toLp
  filter_upwards [round_support n,hARep,hBRep,Lp.coeFn_sub
    (roundH2Gradient (smoothRoundH2 (round n) (round_support n) B hB))
    (roundH2Gradient (smoothRoundH2 (round n) (round_support n) A hA))] with x hx hxA hxB hsub
  rw [hsub,Pi.sub_apply,hxB,hxA]
  change gradS (recoveryHeatPrimitive hn f₀ (b-c)) x-gradS (recoveryHeatPrimitive hn f₀ (a-c)) x = _
  rw [recoveryHeatPrimitive_gradient_difference hn hf₀ ha' hab' hx,
    round_annular_heat_gradient hn ha' hab' hf₀,round_annular_heat_gradient_weak hn ha hab hf]
  have hShift := intervalIntegral.integral_comp_add_right (fun t => gradS (heatApply (kernel n) t f) x)
    (a := a-c) (b := b-c) c
  simp only [sub_add_cancel] at hShift
  rw [← hShift]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (a-c) (b-c) := by simpa only [uIcc_of_le hab'] using ht
  have ht₀ : 0 < t := ha'.trans_le ht'.1
  have hEq (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      heatApply (kernel n) (t+c) f y = heatApply (kernel n) t f₀ y :=
    round_heatApply_semigroup_L2 hn hc ht₀ hf hy
  exact (gradS_eqOn_round hn
    (round_heatApply_smooth_integrable hn (add_pos ht₀ hc) (hf.integrable (by norm_num)))
    (round_heatApply_smooth_integrable hn ht₀ (hf₀₂.integrable (by norm_num))) hEq hx).symm

end YauGap.Recovery
