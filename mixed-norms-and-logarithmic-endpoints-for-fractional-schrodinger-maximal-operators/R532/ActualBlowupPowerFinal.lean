module
public import R532.ActualBlowupLimitTools

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_local_radius {U:Set ℝ}(hU:IsOpen U){c:ℝ}(hc:c∈U){r₀:ℝ}(hr₀:0<r₀):
    ∃R:ℝ,0<R∧R<r₀∧closedBall c R⊆U:=by
  obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hU c hc
  let R:=min (δ/2) (r₀/2)
  have hR:0<R:=lt_min (by positivity) (by positivity)
  refine ⟨R,hR,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hx
  apply hBall
  exact (mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))

/-- The exact sharp power blowup constant, on any nonempty open output
set (global and every bounded nonempty interval included). -/
theorem actualBlowup_power_final {α:ℝ}(hα:0<α)(hα1:α<1){U:Set ℝ}
    (hU:IsOpen U)(hne:U.Nonempty)(p:Bool):
    Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2+ε) 0 U p).toReal)
      (𝓝[>] 0) (𝓝 (actualBlowupAnswer α)):=by
  obtain ⟨c,hc⟩:=hne
  let L:=actualBlowupAnswer α
  have hL:Tendsto (fun η:ℝ=>(1-η)*L) (𝓝[>] 0) (𝓝 L):=by
    have H:Continuous (fun η:ℝ=>(1-η)*L):=(continuous_const.sub continuous_id).mul continuous_const
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have hH:Tendsto (fun η:ℝ=>(1+η)*L) (𝓝[>] 0) (𝓝 L):=by
    have H:Continuous (fun η:ℝ=>(1+η)*L):=(continuous_const.add continuous_id).mul continuous_const
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply actualBlowup_limit_approx _ _ _ _ hL hH
  intro η hη
  obtain ⟨r₀,B,hr₀,hr₀1,hB,hNear⟩:=actualBlowup_near_power hα hα1 hη.1 hη.2
  obtain ⟨R,hR,hR₀,hBall⟩:=actualBlowup_local_radius hU hc hr₀
  have hR1:R<1:=hR₀.trans hr₀1
  obtain ⟨C,hC,hFar⟩:=actualBlowup_uniform_away hα hα1 (slo:=α/2) (D:=2)
    (by positivity) (by linarith) (by norm_num) hR hR1
  let A:=fun r:ℝ=>B*r^(α/2-1)
  have hA:IntegrableOn A (Ioc 0 R):=((actualBlowup_radial_power_integral (p:=α/2) (by positivity) hR).1).const_mul B
  have hA0:∀r∈Ioc (0:ℝ) R,0≤A r:=fun r hr=>mul_nonneg hB.le (Real.rpow_nonneg hr.1.le _)
  let M:=2*(∫r in Ioc (0:ℝ) R,A r)+C*(∫r,actualBlowupAwayShape α r)
  let Q:=fun ε:ℝ=>actualBlowupCoefficient α*(1-α)*α^(-ε/(1-α))*R^(ε/(1-α))
  let lo:=fun ε:ℝ=>2*(1-η)*Q ε
  let hi:=fun ε:ℝ=>2*(1+η)*Q ε+ε*M
  have hQ:=actualBlowup_power_main_tendsto hα hα1 hR
  have hE:Tendsto (fun ε:ℝ=>ε*M) (𝓝[>] 0) (𝓝 0):=by
    have H:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using H.mul_const M
  have hlo:Tendsto lo (𝓝[>] 0) (𝓝 ((1-η)*L)):=by
    have H:=hQ.const_mul (2*(1-η))
    convert H using 1 <;> dsimp[lo,Q,L,actualBlowupAnswer] <;> ring
  have hhi:Tendsto hi (𝓝[>] 0) (𝓝 ((1+η)*L)):=by
    have H:=(hQ.const_mul (2*(1+η))).add hE
    convert H using 1 <;> dsimp[hi,Q,L,actualBlowupAnswer] <;> ring
  refine ⟨lo,hi,hlo,hhi,?_⟩
  have hε:∀ᶠ ε in 𝓝[>] (0:ℝ),ε∈Ioo (0:ℝ) ((1-α)/4):=by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      (Iio_mem_nhds (show 0<(1-α)/4 by positivity))] with ε hε hε'
    exact ⟨hε,hε'⟩
  filter_upwards [hε] with ε hε
  let P:=actualBlowupPowerProfile α ε
  obtain ⟨hP,hPe⟩:=actualBlowup_powerProfile_integral hα hα1 hε.1 hR
  have hP0:∀r∈Ioc (0:ℝ) R,0≤P r:=fun r hr=>
    mul_nonneg (mul_nonneg (actualBlowupCoefficient_pos hα hα1).le (Real.rpow_nonneg hα.le _)) (Real.rpow_nonneg hr.1.le _)
  have hs:α/2+ε∈Icc (α/2) (1/2):=⟨by linarith [hε.1],by linarith [hε.2]⟩
  obtain ⟨D,hD,hDp,hTrunc⟩:=actualEndpoint_common_envelope_power hα hα1 (show α/2<α/2+ε by linarith [hε.1])
    (hs.2.trans_lt (by norm_num)) 0 0 0
  have hZ:(0:ℝ)∈Icc 0 2:=by norm_num
  have hSand:=actualBlowup_operator_sandwich hα hα1 (show 0<α/2+ε by linarith [hε.1])
    hR hR1.le (show 0≤1-η by linarith [hη.2]) (show 0≤1+η by linarith [hη.1]) hC.le
    hU c hc hBall p hD hDp (fun t ht r hr=>(hTrunc t ht r hr).2) P A hP hA hP0 hA0
    (fun t ht r hr=>(hNear ε hε r ⟨hr.1,hr.2.trans_lt hR₀⟩).1 t ht)
    (by simpa only [actualBlowupAwayShape,mul_ite,mul_one] using hFar _ hs 0 hZ 0 hZ 0 hZ)
    (fun r hr=>(hNear ε hε r ⟨hr.1,hr.2.trans_lt hR₀⟩).2)
  have hPe':ε*(∫r in Ioc (0:ℝ) R,P r)=Q ε:=hPe
  constructor
  · have H:=mul_le_mul_of_nonneg_left hSand.2.1 hε.1.le
    rw [show ε*(2*(1-η)*(∫r in Ioc (0:ℝ) R,P r))=2*(1-η)*(ε*(∫r in Ioc (0:ℝ) R,P r)) by ring,hPe'] at H
    exact H
  · have H:=mul_le_mul_of_nonneg_left hSand.2.2 hε.1.le
    rw [show ε*(2*(∫r in Ioc (0:ℝ) R,A r)+2*(1+η)*(∫r in Ioc (0:ℝ) R,P r)+C*(∫r,actualBlowupAwayShape α r))=
      2*(1+η)*(ε*(∫r in Ioc (0:ℝ) R,P r))+ε*M by dsimp[M];ring,hPe'] at H
    exact H

end
end R532
