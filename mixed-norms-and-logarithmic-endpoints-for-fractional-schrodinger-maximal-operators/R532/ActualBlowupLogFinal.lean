module
public import R532.ActualBlowupPowerFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- The exact sharp logarithmic blowup constant, retaining both
complex-input endpoints and arbitrary nonempty open output sets. -/
theorem actualBlowup_log_final {α:ℝ}(hα:0<α)(hα1:α<1){U:Set ℝ}
    (hU:IsOpen U)(hne:U.Nonempty)(p:Bool):
    Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2) (1+ε) U p).toReal)
      (𝓝[>] 0) (𝓝 (actualBlowupAnswer α)):=by
  obtain ⟨c,hc⟩:=hne
  let L:=actualBlowupAnswer α
  have hL:Tendsto (fun η:ℝ=>((1-η)*(1+η)^(-2:ℝ))*L) (𝓝[>] 0) (𝓝 L):=by
    simpa only [one_mul] using actualBlowup_log_lowerCoefficient_tendsto.mul_const L
  have hH:Tendsto (fun η:ℝ=>((1+η)*(1-η)^(-2:ℝ))*L) (𝓝[>] 0) (𝓝 L):=by
    simpa only [one_mul] using actualBlowup_log_upperCoefficient_tendsto.mul_const L
  apply actualBlowup_limit_approx _ _ _ _ hL hH
  intro η hη
  obtain ⟨r₀,B,hr₀,hr₀1,hB,hNear⟩:=actualBlowup_near_log hα hα1 hη.1 hη.2
  obtain ⟨R,hR,hR₀,hBall⟩:=actualBlowup_local_radius hU hc hr₀
  have hR1:R<1:=hR₀.trans hr₀1
  obtain ⟨C,hC,hFar⟩:=actualBlowup_uniform_away hα hα1 (slo:=α/2) (D:=2)
    (by positivity) (by linarith) (by norm_num) hR hR1
  let A:=fun r:ℝ=>B*r^(α/2-1)+(1+η)*actualBlowupCoefficient α*r^(η/4-1)
  have hCoef:=actualBlowupCoefficient_pos hα hα1
  have hA:IntegrableOn A (Ioc 0 R):=(((actualBlowup_radial_power_integral (p:=α/2) (by positivity) hR).1).const_mul B).add
    (((actualBlowup_radial_power_integral (p:=η/4) (by linarith [hη.1]) hR).1).const_mul ((1+η)*actualBlowupCoefficient α))
  have hA0:∀r∈Ioc (0:ℝ) R,0≤A r:=fun r hr=>add_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hr.1.le _))
    (mul_nonneg (mul_nonneg (by linarith [hη.1]) hCoef.le) (Real.rpow_nonneg hr.1.le _))
  let M:=2*(∫r in Ioc (0:ℝ) R,A r)+C*(∫r,actualBlowupAwayShape α r)
  let Q:=fun ε:ℝ=>actualBlowupCoefficient α*(1-α)^(1+ε)*(Real.log (1/R))^(-ε)
  let a:=(1-η)*(1+η)^(-2:ℝ)
  let b:=(1+η)*(1-η)^(-2:ℝ)
  let lo:=fun ε:ℝ=>2*a*Q ε
  let hi:=fun ε:ℝ=>2*b*Q ε+ε*M
  have hQ:=actualBlowup_log_main_tendsto hα hα1 hR hR1
  have hE:Tendsto (fun ε:ℝ=>ε*M) (𝓝[>] 0) (𝓝 0):=by
    have H:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using H.mul_const M
  have hlo:Tendsto lo (𝓝[>] 0) (𝓝 (a*L)):=by
    have H:=hQ.const_mul (2*a)
    convert H using 1 <;> dsimp[lo,Q,L,actualBlowupAnswer] <;> ring
  have hhi:Tendsto hi (𝓝[>] 0) (𝓝 (b*L)):=by
    have H:=(hQ.const_mul (2*b)).add hE
    convert H using 1 <;> dsimp[hi,Q,L,actualBlowupAnswer] <;> ring
  refine ⟨lo,hi,hlo,hhi,?_⟩
  have hε:∀ᶠ ε in 𝓝[>] (0:ℝ),ε∈Ioo (0:ℝ) 1:=by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      (Iio_mem_nhds zero_lt_one)] with ε hε hε'
    exact ⟨hε,hε'⟩
  filter_upwards [hε] with ε hε
  let P:=actualBlowupLogProfile α ε
  obtain ⟨hP,hPe⟩:=actualBlowup_logProfile_integral hα hα1 hε.1 hR hR1
  have hP0:∀r∈Ioc (0:ℝ) R,0≤P r:=fun r hr=>(actualBlowup_logProfile_pos hα hα1 hr.1 (hr.2.trans_lt hR1)).le
  have hs:α/2∈Icc (α/2) (1/2):=⟨le_rfl,by linarith⟩
  obtain ⟨D,hD,hDp,hTrunc⟩:=actualEndpoint_common_envelope_log hα hα1 (show 1<1+ε by linarith [hε.1])
  have hZ:(0:ℝ)∈Icc 0 2:=by norm_num
  have hG:1+ε∈Icc (0:ℝ) 2:=⟨by linarith [hε.1],by linarith [hε.2]⟩
  have ha:0≤a:=mul_nonneg (sub_nonneg.mpr hη.2.le) (Real.rpow_nonneg (by linarith [hη.1]) _)
  have hb:0≤b:=mul_nonneg (by linarith [hη.1]) (Real.rpow_nonneg (sub_nonneg.mpr hη.2.le) _)
  have hSand:=actualBlowup_operator_sandwich hα hα1 (show 0<α/2 by positivity)
    hR hR1.le ha hb hC.le
    hU c hc hBall p hD hDp (fun t ht r hr=>(hTrunc t ht r hr).2) P A hP hA hP0 hA0
    (fun t ht r hr=>(hNear ε hε r ⟨hr.1,hr.2.trans_lt hR₀⟩).1 t ht)
    (by simpa only [actualBlowupAwayShape,mul_ite,mul_one] using hFar _ hs _ hG 0 hZ 0 hZ)
    (fun r hr=>(hNear ε hε r ⟨hr.1,hr.2.trans_lt hR₀⟩).2)
  have hPe':ε*(∫r in Ioc (0:ℝ) R,P r)=Q ε:=hPe
  constructor
  · have H:=mul_le_mul_of_nonneg_left hSand.2.1 hε.1.le
    rw [show ε*(2*a*(∫r in Ioc (0:ℝ) R,P r))=2*a*(ε*(∫r in Ioc (0:ℝ) R,P r)) by ring,hPe'] at H
    exact H
  · have H:=mul_le_mul_of_nonneg_left hSand.2.2 hε.1.le
    rw [show ε*(2*(∫r in Ioc (0:ℝ) R,A r)+2*b*(∫r in Ioc (0:ℝ) R,P r)+C*(∫r,actualBlowupAwayShape α r))=
      2*b*(ε*(∫r in Ioc (0:ℝ) R,P r))+ε*M by dsimp[M];ring,hPe'] at H
    exact H

/-- Literal Proposition 2.2 of the original R532 paper. False means the
L1 endpoint and true the L∞ endpoint; U can be the whole line or any
nonempty bounded open interval, exactly the global/local norms. -/
theorem actual_proposition2_2 {α:ℝ}(hα:0<α)(hα1:α<1)(U:Set ℝ)(hU:IsOpen U)(hne:U.Nonempty)(p:Bool):
    Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2+ε) 0 U p).toReal)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2*α*(1-α)/Real.pi)))∧
    Tendsto (fun ε:ℝ=>ε*(actualBlowupNorm α (α/2) (1+ε) U p).toReal)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2*α*(1-α)/Real.pi))):=by
  rw [←actualBlowupAnswer_eq hα hα1]
  exact ⟨actualBlowup_power_final hα hα1 hU hne p,actualBlowup_log_final hα hα1 hU hne p⟩

end
end R532
