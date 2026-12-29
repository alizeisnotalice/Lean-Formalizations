module
public import R532.ActualBlowupOperatorSandwich

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

def actualBlowupAnswer (α:ℝ):ℝ:=2*actualBlowupCoefficient α*(1-α)

theorem actualBlowupAnswer_eq {α:ℝ}(hα:0<α)(hα1:α<1):
    actualBlowupAnswer α=Real.sqrt (2*α*(1-α)/Real.pi):=by
  have hC:=actualBlowupCoefficient_pos hα hα1
  apply (sq_eq_sq₀ (by unfold actualBlowupAnswer; positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  unfold actualBlowupAnswer actualBlowupCoefficient
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero,(sub_pos.mpr hα1).ne'] <;> ring

theorem actualBlowup_limit_approx
    (f l u:ℝ→ℝ)(L:ℝ)
    (hl:Tendsto l (𝓝[>] (0:ℝ)) (𝓝 L))(hu:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 L))
    (h:∀η∈Ioo (0:ℝ) 1,∃lo hi:ℝ→ℝ,Tendsto lo (𝓝[>] (0:ℝ)) (𝓝 (l η))∧
        Tendsto hi (𝓝[>] (0:ℝ)) (𝓝 (u η))∧∀ᶠε in 𝓝[>] (0:ℝ),lo ε≤f ε∧f ε≤hi ε):
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L):=by
  have hη:∀ᶠη in 𝓝[>] (0:ℝ),η∈Ioo (0:ℝ) 1:=by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (Iio_mem_nhds zero_lt_one)] with η hη hη1
    exact ⟨hη,hη1⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨η,hη',hηa⟩:=((hη.and ((tendsto_order.1 hl).1 a ha)).exists)
    obtain ⟨lo,hi,hlo,hhi,H⟩:=h η hη'
    filter_upwards [H,(tendsto_order.1 hlo).1 a hηa] with ε hε hε'
    exact hε'.trans_le hε.1
  · intro a ha
    obtain ⟨η,hη',hηa⟩:=((hη.and ((tendsto_order.1 hu).2 a ha)).exists)
    obtain ⟨lo,hi,hlo,hhi,H⟩:=h η hη'
    filter_upwards [H,(tendsto_order.1 hhi).2 a hηa] with ε hε hε'
    exact hε.2.trans_lt hε'

theorem actualBlowup_power_main_tendsto {α R:ℝ}(hα:0<α)(hα1:α<1)(hR:0<R):
    Tendsto (fun ε:ℝ=>actualBlowupCoefficient α*(1-α)*α^(-ε/(1-α))*R^(ε/(1-α)))
      (𝓝[>] 0) (𝓝 (actualBlowupCoefficient α*(1-α))):=by
  have hC:Tendsto (fun ε:ℝ=> -ε/(1-α)) (𝓝[>] 0) (𝓝 0):=by
    have H:Continuous (fun ε:ℝ=> -ε/(1-α)):=continuous_id.neg.div_const _
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have hD:Tendsto (fun ε:ℝ=> ε/(1-α)) (𝓝[>] 0) (𝓝 0):=by
    have H:Continuous (fun ε:ℝ=> ε/(1-α)):=continuous_id.div_const _
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have H1: Tendsto (fun ε:ℝ=>α^(-ε/(1-α))) (𝓝[>] 0) (𝓝 1):=by
    have H:=(Real.continuous_const_rpow hα.ne').continuousAt.tendsto.comp hC
    rw [Real.rpow_zero] at H
    exact H.congr (fun ε=>rfl)
  have H2: Tendsto (fun ε:ℝ=>R^(ε/(1-α))) (𝓝[>] 0) (𝓝 1):=by
    have H:=(Real.continuous_const_rpow hR.ne').continuousAt.tendsto.comp hD
    rw [Real.rpow_zero] at H
    exact H.congr (fun ε=>rfl)
  simpa only [mul_one] using (H1.const_mul (actualBlowupCoefficient α*(1-α))).mul H2

theorem actualBlowup_log_main_tendsto {α R:ℝ}(hα:0<α)(hα1:α<1)(hR:0<R)(hR1:R<1):
    Tendsto (fun ε:ℝ=>actualBlowupCoefficient α*(1-α)^(1+ε)*(Real.log (1/R))^(-ε))
      (𝓝[>] 0) (𝓝 (actualBlowupCoefficient α*(1-α))):=by
  have hU:0<Real.log (1/R):=Real.log_pos ((one_lt_div hR).2 (by simpa using hR1))
  have hC:Tendsto (fun ε:ℝ=>1+ε) (𝓝[>] 0) (𝓝 1):=by
    have H:Continuous (fun ε:ℝ=>1+ε):=continuous_const.add continuous_id
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have hD:Tendsto (fun ε:ℝ=> -ε) (𝓝[>] 0) (𝓝 0):=by
    have H:Continuous (fun ε:ℝ=> -ε):=continuous_id.neg
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have H1:Tendsto (fun ε:ℝ=>(1-α)^(1+ε)) (𝓝[>] 0) (𝓝 (1-α)):=by
    have H:=(Real.continuous_const_rpow (sub_pos.mpr hα1).ne').continuousAt.tendsto.comp hC
    rw [Real.rpow_one] at H
    exact H.congr (fun ε=>rfl)
  have H2:Tendsto (fun ε:ℝ=>(Real.log (1/R))^(-ε)) (𝓝[>] 0) (𝓝 1):=by
    have H:=(Real.continuous_const_rpow hU.ne').continuousAt.tendsto.comp hD
    rw [Real.rpow_zero] at H
    exact H.congr (fun ε=>rfl)
  simpa only [mul_one] using (H1.const_mul (actualBlowupCoefficient α)).mul H2

theorem actualBlowup_log_lowerCoefficient_tendsto:
    Tendsto (fun η:ℝ=>(1-η)*(1+η)^(-2:ℝ)) (𝓝[>] 0) (𝓝 1):=by
  have H:ContinuousAt (fun η:ℝ=>1+η) (0:ℝ):=continuous_const.continuousAt.add continuous_id.continuousAt
  have H':ContinuousAt (fun η:ℝ=>(1+η)^(-2:ℝ)) (0:ℝ):=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).comp H
  have H'':ContinuousAt (fun η:ℝ=>(1-η)*(1+η)^(-2:ℝ)) (0:ℝ):=
    (continuous_const.continuousAt.sub continuous_id.continuousAt).mul H'
  simpa using H''.tendsto.mono_left nhdsWithin_le_nhds

theorem actualBlowup_log_upperCoefficient_tendsto:
    Tendsto (fun η:ℝ=>(1+η)*(1-η)^(-2:ℝ)) (𝓝[>] 0) (𝓝 1):=by
  have H:ContinuousAt (fun η:ℝ=>1-η) (0:ℝ):=continuous_const.continuousAt.sub continuous_id.continuousAt
  have H':ContinuousAt (fun η:ℝ=>(1-η)^(-2:ℝ)) (0:ℝ):=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).comp H
  have H'':ContinuousAt (fun η:ℝ=>(1+η)*(1-η)^(-2:ℝ)) (0:ℝ):=
    (continuous_const.continuousAt.add continuous_id.continuousAt).mul H'
  simpa using H''.tendsto.mono_left nhdsWithin_le_nhds

end
end R532
