module

public import Gap.Angular.MovingDualBandSummation

open MeasureTheory Filter Set
open scoped Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- Summing the dyadic square-root costs and integrating in the actual
Pareto scale law of (W16) is uniformly bounded over every finite band list. -/
theorem moving_dual_pareto_sum {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ C > 0, ∀ I : Finset ℤ,
      let F (z : ℝ) := (96/z^97)*(1+z)*
        (∑ j ∈ I,Real.sqrt (1+(2:ℝ)^j)*
          Real.exp (-c*(max 0 (|(j:ℝ)| * Real.log 2-b-144*Real.log (1+z)))^2))
      IntegrableOn F (Ioi 1) ∧ (∫ z in Ioi 1,F z) ≤ C := by
  obtain ⟨D,hD,hSum⟩ := moving_dual_band_gaussian_summation hc
  let M := 96*D*Real.exp ((9/16)*b)
  let G (z : ℝ) := M*(z^(-97:ℝ)*(1+z)^(82:ℝ))
  have hM : 0 < M := by unfold M; positivity
  have hGi : IntegrableOn G (Ioi 1) := moving_dual_mellin_envelope_integrable.const_mul M
  have hG₀ : 0 ≤ ∫ z in Ioi 1,G z := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans hz
    unfold G
    positivity
  refine ⟨1+∫ z in Ioi 1,G z,(by linarith only [hG₀]),?_⟩
  intro I F
  have hF0 (z : ℝ) (hz : 1 < z) : 0 ≤ F z := by
    have hz₀ : 0 < z := zero_lt_one.trans hz
    unfold F
    positivity
  have hW (z : ℝ) (hz : 1 < z) :
      (∑ j ∈ I,Real.sqrt (1+(2:ℝ)^j)*
        Real.exp (-c*(max 0 (|(j:ℝ)| * Real.log 2-b-144*Real.log (1+z)))^2)) ≤
      D*Real.exp ((9/16)*b)*(1+z)^(81:ℝ) := by
    have hz₀ : 0 < z := zero_lt_one.trans hz
    have hL : 0 ≤ b+144*Real.log (1+z) :=
      add_nonneg hb (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hz₀.le)))
    obtain ⟨hw,hDw⟩ := hSum (b+144*Real.log (1+z)) hL
    let w (j : ℤ) := Real.sqrt (1+(2:ℝ)^j)*
      Real.exp (-c*(max 0 (|(j:ℝ)| * Real.log 2-(b+144*Real.log (1+z))))^2)
    change Summable w at hw
    change (∑' j,w j) ≤ _ at hDw
    have hEq : D*Real.exp ((9/16)*(b+144*Real.log (1+z))) =
        D*Real.exp ((9/16)*b)*(1+z)^(81:ℝ) := by
      rw [show (9/16:ℝ)*(b+144*Real.log (1+z)) = (9/16)*b+Real.log (1+z)*81 by ring,Real.exp_add,
        Real.rpow_def_of_pos (by positivity : 0 < 1+z)]
      ring
    calc
      _ = ∑ j ∈ I,w j := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold w
        rw [sub_sub]
      _ ≤ ∑' j,w j := hw.sum_le_tsum I (fun j _ ↦ by unfold w; positivity)
      _ ≤ _ := hDw.trans_eq hEq
  have hDom (z : ℝ) (hz : 1 < z) : F z ≤ G z := by
    have hz₀ : 0 < z := zero_lt_one.trans hz
    refine (mul_le_mul_of_nonneg_left (hW z hz) (by positivity : 0 ≤ (96/z^97)*(1+z))).trans_eq ?_
    unfold G M
    have he : z^(-97:ℝ) = (z^97)⁻¹ := by
      rw [Real.rpow_neg hz₀.le,show (97:ℝ) = (97:ℕ) from rfl,Real.rpow_natCast]
    have hZ : (1+z)*(1+z)^(81:ℝ) = (1+z)^(82:ℝ) := by
      calc
        _ = (1+z)^(1:ℝ)*(1+z)^(81:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (by positivity : 0 < 1+z)]; norm_num
    rw [he,← hZ]
    ring
  have hLog : ContinuousOn (fun z : ℝ ↦ Real.log (1+z)) (Ioi 1) := by
    intro z hz
    have hz₀ : 0 < z := zero_lt_one.trans (show 1 < z from hz)
    exact ((continuous_const.add continuous_id).continuousAt.log (by positivity : 1+z ≠ 0)).continuousWithinAt
  have hBase : ContinuousOn (fun z : ℝ ↦ 96/z^97*(1+z)) (Ioi 1) :=
    ((continuous_const.continuousOn : ContinuousOn (fun _ : ℝ ↦ (96:ℝ)) (Ioi 1)).div
      (continuous_id.continuousOn.pow 97)
      (fun z hz ↦ pow_ne_zero _ (zero_lt_one.trans (show 1 < z from hz)).ne')).mul
        (continuous_const.continuousOn.add continuous_id.continuousOn)
  have hCont : ContinuousOn F (Ioi 1) := by
    unfold F
    refine hBase.mul (continuousOn_finsetSum I fun j hj ↦ ?_)
    have hShift : ContinuousOn (fun z : ℝ ↦ |(j:ℝ)| * Real.log 2-b-144*Real.log (1+z)) (Ioi 1) :=
      continuous_const.continuousOn.sub (continuous_const.continuousOn.mul hLog)
    have hMax : ContinuousOn (fun z : ℝ ↦ max 0 (|(j:ℝ)| * Real.log 2-b-144*Real.log (1+z))) (Ioi 1) := by
      have hE (x : ℝ) : max 0 x = (x+|x|)/2 := by
        by_cases hx : 0 ≤ x
        · rw [max_eq_right hx,abs_of_nonneg hx]; ring
        · rw [max_eq_left (le_of_not_ge hx),abs_of_neg (lt_of_not_ge hx)]; ring
      simp_rw [hE]
      exact (hShift.add hShift.abs).div_const 2
    have hExp : ContinuousOn (fun z : ℝ ↦ Real.exp (-c*(max 0 (|(j:ℝ)| * Real.log 2-b-144*Real.log (1+z)))^2))
        (Ioi 1) := Real.continuous_exp.comp_continuousOn (continuous_const.continuousOn.mul
          (hMax.pow 2))
    exact continuous_const.continuousOn.mul hExp
  have hFi : IntegrableOn F (Ioi 1) := by
    apply hGi.mono' (hCont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (hF0 z hz)]
    exact hDom z hz
  refine ⟨hFi,(integral_mono_ae hFi hGi ?_).trans (le_add_of_nonneg_left zero_le_one)⟩
  exact (ae_restrict_mem measurableSet_Ioi).mono hDom

end YauGap.Geometry
