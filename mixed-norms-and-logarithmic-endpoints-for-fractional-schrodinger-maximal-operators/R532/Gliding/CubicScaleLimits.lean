module
public import R532.Gliding.CubicObservationLip

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem cubicPacketV_zero {α:ℝ}(hα:α<1):Tendsto (cubicPacketV α) atTop (𝓝 0):=by
  unfold cubicPacketV
  simpa only [neg_sub,mul_zero] using (tendsto_rpow_neg_atTop (show 0<1-α by linarith)).const_mul α

theorem cubicPacketR_zero {α a:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):Tendsto (cubicPacketR α a) atTop (𝓝 0):=by
  have H: Tendsto (fun N:ℝ=>a^(2/3:ℝ)*N^(-(1-α*(2/3)))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show 0<1-α*(2/3) by linarith)).const_mul (a^(2/3:ℝ))
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  unfold cubicPacketR cubicPacketLambda
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),show (1/3:ℝ)*(2:ℕ)=2/3 by norm_num,
    Real.mul_rpow ha.le (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le,mul_div_assoc]
  congr 1
  conv_rhs=>rhs;rw [← Real.rpow_one N]
  rw [← Real.rpow_sub hN]
  congr 1
  ring

theorem cubicLogLambda_linear_small {α a:ℝ}(hα:0<α)(ha:0<a):
    Tendsto (fun N:ℝ=>Real.log N/cubicPacketLambda α a N) atTop (𝓝 0):=by
  apply squeeze_zero' _ _ (cubicLogLambda_small hα ha)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    exact div_nonneg (Real.log_nonneg hN) (cubicPacketLambda_pos ha (zero_lt_one.trans_le hN)).le
  · filter_upwards [eventually_ge_atTop (1:ℝ),(cubicPacketLambda_tends hα ha).eventually_ge_atTop 1] with N hN hlam
    exact div_le_div_of_nonneg_left (Real.log_nonneg hN) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hlam))
      ((Real.sqrt_le_iff).mpr ⟨(zero_lt_one.trans_le hlam).le,by nlinarith⟩)

end
end R532
