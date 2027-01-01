module

public import Gap.Endpoint.BaseMaskFamily
public import Gap.Recovery.RoundHeatWeak

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Recovery
open scoped ContDiff Topology

variable {n : ℕ}

private theorem amplitudeLevel_tendsto : Tendsto amplitudeLevel atTop atTop := by
  unfold amplitudeLevel
  simpa only [div_eq_mul_inv] using
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const
      (by norm_num : (0:ℝ) < 2⁻¹)

/-- At every fixed input and mask order, all sufficiently high retained
labels have identically zero physical graph representatives. -/
theorem eventually_baseMaskGraph_eq_zero (hn : 0 < n)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {j : ℕ} (hj : 0 < j) :
    ∃ N : ℕ, (∀ i ≥ N, baseMaskGraph ha hj i = 0) ∧
      ∀ᵐ x ∂round n, |a x| < amplitudeLevel N := by
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) ha.continuous.continuousOn
  let B := max C 1
  let q := (2:ℝ)^(-(2*(j:ℝ)))
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 := by
    unfold q
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (amplitudeLevel_tendsto.eventually_gt_atTop (B/q))
  have hN₀ (i : ℕ) (hi : N ≤ i) : B < amplitudeLevel i*q := (div_lt_iff₀ hq).mp (hN i hi)
  have hB' : ∀ᵐ x ∂round n, |a x| ≤ B :=
    hC.mono fun x hx => (Real.norm_eq_abs (a x) ▸ hx).trans (le_max_left _ _)
  refine ⟨N,?_,hB'.mono fun x hx => hx.trans_lt ((hN₀ N le_rfl).trans_le
    (mul_le_of_le_one_right (amplitudeLevel_pos N).le hq₁))⟩
  intro i hi
  apply roundH2Value_injective hn
  rw [map_zero]
  apply Lp.ext
  let z := amplitudeMask dyadicAmplitudeCutoff j (retainedMaskLabel i) ∘ a
  have hzS : ContDiff ℝ ∞ z := (amplitudeMask_smooth dyadicAmplitudeCutoff_smooth
    (fun _ => dyadicAmplitudeCutoff_zero) hj (retainedMaskLabel i)).comp ha
  have hz : roundH2Value (baseMaskGraph ha hj i) =ᵐ[round n] z :=
    (memLp_roundSupport (round_support n) hzS.continuous).coeFn_toLp
  filter_upwards [hz,hB',Lp.coeFn_zero ℝ 2 (round n)] with x hx hax hzero
  rw [hx,hzero]
  change amplitudeMask dyadicAmplitudeCutoff j (retainedMaskLabel i) (a x) = 0
  by_cases haa : a x = 0
  · simp [haa,amplitudeMask]
  have hra : 0 < |a x|/amplitudeLevel i := div_pos (abs_pos.mpr haa) (amplitudeLevel_pos i)
  have hr : |a x|/amplitudeLevel i < q := (div_lt_iff₀ (amplitudeLevel_pos i)).mpr
    (by rw [mul_comm]; exact hax.trans_lt (hN₀ i hi))
  have hLog : Real.logb 2 (|a x|/amplitudeLevel i) < -(2*(j:ℝ)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hra).mpr hr
  have hL : Real.logb 2 (|a x|/amplitudeLevel i)/(j:ℝ) < -2 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < j)).mpr
    linarith only [hLog]
  have hCut : 2 < |Real.logb 2 (|a x|/amplitudeLevel i)/(j:ℝ)| :=
    (by linarith only [hL] : 2 < -(Real.logb 2 (|a x|/amplitudeLevel i)/(j:ℝ))).trans_le
      (neg_le_abs _)
  rw [amplitudeMask_formula haa,show amplitudeScale (retainedMaskLabel i) = amplitudeLevel i
    from amplitudeScale_sub_one_eq_level i,dyadicAmplitudeCutoff_zero hCut,mul_zero]

end YauGap.Endpoint
