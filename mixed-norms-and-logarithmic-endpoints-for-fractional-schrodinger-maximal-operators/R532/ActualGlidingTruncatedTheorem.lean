module
public import R532.ActualGlidingTruncatedNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Quantitative conversion from fixed-scale real packet witnesses to
the exact weak operator constant, with c chosen before all M and the
actual angular bandwidth constraint. -/
theorem paperTruncated_rate_from_stage {α s a k:ℝ}{p:ℝ≥0∞}{U:Set ℝ}
    (hk:0<k)(hU:IsOpen U)(hne:U.Nonempty)(rate:ℝ→ℝ)
    (hRate:∀ᶠ M in atTop,0<rate M)
    (hStage:∀(B:ℝ),1≤B→∀(η:ℝ),0<η→∃c>0,∃C>0,∀ᶠ M:ℝ in atTop,
      ∃f:GlideSchwartz,∃T:Finset ℚ,∃E:Set ℝ,
      MeasurableSet E∧paperTruncatedBand M f∧
      eLpNorm (shortWeightedInput s 0 f) p volume≤ENNReal.ofReal C∧
      (∀t∈T,(t:ℝ)∈Ioo a (2*a))∧
      (∀x∈E,∃t∈T,c*rate M≤‖glideObserve α (t:ℝ) f x‖)∧
      (∀ l r : ℝ, (-B) ≤ l → r ≤ B → ENNReal.ofReal k*volume (Icc l r)≤volume (E∩Icc l r)+ENNReal.ofReal η)):
    ∃c>0,∀ᶠ M:ℝ in atTop,ENNReal.ofReal (c*rate M)≤paperTruncatedWeakConstant α s a M p U:=by
  obtain ⟨B,hB,l,r,hl,hr,hlr,hIU⟩:=paperTruncated_localInterval hU hne
  let d:=k*(r-l)/2
  have hd:0<d:=by unfold d;positivity [sub_pos.mpr hlr]
  obtain ⟨c,hc,C,hC,H⟩:=hStage B hB d hd
  let v:=(1/p).toReal
  let D:=c/C*d^v
  have hD:0<D:=by unfold D;positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [H,hRate] with M hM hR
  obtain ⟨f,T,E,hE,hBand,hNorm,hTimes,hLarge,hMeasure⟩:=hM
  obtain ⟨hJ,hJU,hJ0,hJf,hJm⟩:=paperTruncated_localMass hE hIU hlr hk (η:=d) rfl (hMeasure l r hl hr)
  have hObs:∀x∈E∩Icc l r,∃t:ℚ,(t:ℝ)∈Ioo a (2*a)∧c*rate M≤‖glideObserve α (t:ℝ) f x‖:=by
    intro x hx
    obtain ⟨t,ht,hL⟩:=hLarge x hx.1
    exact ⟨t,hTimes t ht,hL⟩
  have H':=paperTruncatedWitness_ratio (p:=p) hC (mul_pos hc hR) hJ hJU hJ0 hJf f hBand hNorm hObs
  refine le_trans ?_ H'
  have hdP:0≤d^v:=Real.rpow_nonneg hd.le _
  have H'' : ENNReal.ofReal (d^v)≤(volume (E∩Icc l r))^v:=by
    rw [←ENNReal.ofReal_rpow_of_nonneg hd.le (show 0≤v from ENNReal.toReal_nonneg)]
    exact ENNReal.rpow_le_rpow hJm ENNReal.toReal_nonneg
  have hE':D*rate M=(c*rate M/C)*d^v:=by unfold D;ring
  rw [hE',ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right H'' _

/-- Literal original unweighted first endpoint truncated weak norm:
all sufficiently large physical cutoffs M, given any fixed positive
time interval (a,2a) and nonempty open spatial output U. -/
theorem actual_first_endpoint_truncated_weak_constant {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.log (Real.log M))≤paperTruncatedWeakConstant α (α/2) a M 1 U:=by
  apply paperTruncated_rate_from_stage (k:=1/2) (rate:=fun M=>Real.log (Real.log M)) (by norm_num) hU hne
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with M hM
    have H:=Real.log_lt_log (Real.exp_pos 1) hM
    rw [Real.log_exp] at H
    exact Real.log_pos H
  · intro B hB η hη
    obtain ⟨c,hc,C,hC,H⟩:=actual_first_endpoint_truncated_rate hα hα1 ha hB hη
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [H] with M hM
    obtain ⟨f,T,E,hReal,hE,hN,hBand,hT,hO,hMeas⟩:=hM
    have hN':(eLpNorm (shortWeightedInput (α/2) 0 f) 1 volume).toReal≤C:=by
      rw [←SchwartzMap.norm_toLp]
      exact hN
    have hNorm:eLpNorm (shortWeightedInput (α/2) 0 f) 1 volume≤ENNReal.ofReal C:=by
      rw [←ENNReal.ofReal_toReal ((shortWeightedInput (α/2) 0 f).eLpNorm_lt_top 1 volume).ne]
      exact ENNReal.ofReal_le_ofReal hN'
    exact ⟨f,T,E,hE,hBand,hNorm,hT,hO,hMeas⟩

/-- Literal original cubic p=q=3 unweighted truncated weak constant.
The actual constructed weighted input is simultaneously bounded in L²
and L∞; the already kernel-checked interpolation gives its L³ norm. -/
theorem actual_cubic_endpoint_truncated_weak_constant {α a:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ∃c>0,∀ᶠ M:ℝ in atTop,
      ENNReal.ofReal (c*Real.sqrt (Real.log (Real.log M)))≤paperTruncatedWeakConstant α (α/6) a M 3 U:=by
  apply paperTruncated_rate_from_stage (k:=1) (rate:=fun M=>Real.sqrt (Real.log (Real.log M))) (by norm_num) hU hne
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with M hM
    apply Real.sqrt_pos.mpr
    have H:=Real.log_lt_log (Real.exp_pos 1) hM
    rw [Real.log_exp] at H
    exact Real.log_pos H
  · intro B hB η hη
    obtain ⟨c,hc,C,hC,H⟩:=actual_cubic_endpoint_truncated_rate hα hα1 ha hB hη
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [H] with M hM
    obtain ⟨f,T,E,hReal,hE,hN2,hNInf,hBand,hT,hO,hMeas⟩:=hM
    let g:=shortWeightedInput (α/6) 0 f
    have he:g=cubicPhysicalWeight α 0 0 f:=rfl
    have h2:(eLpNorm g 2 volume).toReal≤C:=by rw [←SchwartzMap.norm_toLp,he];exact hN2
    have hInf:(eLpNorm g ⊤ volume).toReal≤C:=by rw [←SchwartzMap.norm_toLp,he];exact hNInf
    have h3:=mixedNecessity_Lp_from_two_top g hC (p:=3) (by norm_num) h2 hInf
    have hNorm:eLpNorm g 3 volume≤ENNReal.ofReal C:=by
      rw [←ENNReal.ofReal_toReal (g.eLpNorm_lt_top 3 volume).ne]
      exact ENNReal.ofReal_le_ofReal h3
    refine ⟨f,T,E,hE,hBand,hNorm,hT,hO,?_⟩
    intro l r hl hr
    simpa using hMeas l r hl hr

end
end R532
