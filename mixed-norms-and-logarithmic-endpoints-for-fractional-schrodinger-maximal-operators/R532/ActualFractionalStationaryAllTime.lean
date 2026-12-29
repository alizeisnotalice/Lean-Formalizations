module
public import R532.ActualFractionalStationaryLiteral
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFractionalPhysical_parameter_limit_all_time {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(γ κ τ:ℝ):
    let N:=actualStarNfromL α t
    let x:=fun L=>α*L^2/N L
    Tendsto (fun L:ℝ=>actualFractionalDephase α L*((L:ℂ)*
      (((N L)^(s-1)*actualLogWeight γ κ τ (N L):ℝ):ℂ)*(2*(Real.pi:ℂ))*
        actualFractionalKernel α s γ κ τ t (x L))) atTop
      (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  let N:=actualStarNfromL α t
  let x:=fun L=>α*L^2/N L
  let N':=fun L:ℝ=>max 1 (N L)
  have hNinf:Tendsto N atTop atTop:=actualStarNfromL_atTop hα ht
  have hE:∀ᶠ L in atTop,N' L=N L:=by
    filter_upwards [hNinf.eventually_ge_atTop 1] with L hL
    exact max_eq_right hL
  have H:=actual_fractional_full_stationary hα hα1 hs hs1 γ κ τ N' (fun _ _=>le_max_left _ _) (hNinf.congr' (Filter.EventuallyEq.symm hE))
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),hE,hNinf.eventually_ge_atTop 1] with L hL hEL hNL
  rw [hEL]
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hN0:0<N L:=zero_lt_one.trans_le hNL
  have hX:x L*N L=α*L^2:=by dsimp[x];field_simp
  have hLam:L^2=t*(N L)^α:=actualStarNfromL_phase hα ht hL0
  have E:=actualFractionalPhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC hNL (sq_pos_of_pos hL0) γ κ τ t (x L) hLam hX
    (fun y hy=>(hEnv (N L) hNL y (zero_lt_one.trans_le hy)).2 hy)
  rw [←E]
  change actualFractionalDephase α L*((L:ℂ)*((((N L)^(s-1)*actualLogWeight γ κ τ (N L):ℝ):ℂ)*
    (2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t (x L)))=_
  ring

/-- Actual physical, all-frequency, nonzero-time stationary coefficient
at the original N_* scale, every fixed t in (0,1], 0<s≤1/2. -/
theorem actual_fractional_physical_stationary_all_time {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>actualFractionalDephase α (actualStarScale α t r)*
      ((actualStarScale α t r:ℂ)*(((actualStarFrequency α t r)^(s-1)*
        actualLogWeight γ κ τ (actualStarFrequency α t r):ℝ):ℂ)*(2*(Real.pi:ℂ))*
        actualFractionalKernel α s γ κ τ t r))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  have H:=actualFractionalPhysical_parameter_limit_all_time hα hα1 hs hs1 ht γ κ τ
  dsimp only at H
  apply (H.comp (actualStarScale_atTop hα hα1 ht)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0:0<r:=hr
  have hN:=actualStarNfromL_scale hα ht hr0
  have hN0:=actualStarFrequency_pos hα ht hr0
  have hX:α*(actualStarScale α t r)^2/actualStarFrequency α t r=r:=by
    rw [actualStarScale,Real.sq_sqrt (mul_nonneg ht.le (Real.rpow_nonneg hN0.le α))]
    exact (div_eq_iff hN0.ne').2 (actualStarFrequency_phase hα hα1 ht hr0).symm
  dsimp only [Function.comp_def]
  rw [hN,hX]


theorem actual_fractional_stationary_literal_all_time {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>actualFractionalKernel α s γ κ τ t r/
      actualFractionalStationaryMain α s γ κ τ t r) (𝓝[>] 0) (𝓝 1):=by
  let B:ℂ:=(Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant
  have hB:B≠0:=by
    apply mul_ne_zero
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    · unfold actualFresnelConstant
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have H:Tendsto (fun r:ℝ=>actualFractionalStationaryNormalizer α s γ κ τ t r*
      actualFractionalKernel α s γ κ τ t r) (𝓝[>] 0) (𝓝 B):=by
    have H':=actual_fractional_physical_stationary_all_time hα hα1 hs hs1 ht γ κ τ
    apply H'.congr'
    apply Eventually.of_forall
    intro r
    unfold actualFractionalStationaryNormalizer
    ring
  have H':=H.div_const B
  rw [div_self hB] at H'
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0:0<r:=hr
  have hCross:=actualFractionalStationaryMain_normalized (s:=s) hα hα1 ht hr0 γ κ τ
  change actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=B at hCross
  rw [←hCross]
  have hA:actualFractionalStationaryNormalizer α s γ κ τ t r≠0:=by
    intro he
    rw [he,zero_mul] at hCross
    exact hB hCross.symm
  field_simp [hA]


end
end R532
