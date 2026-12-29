module
public import R532.ActualBlowupEnvelopeNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact norm transfer from genuine two-sided radial kernel bounds.
The lower estimate comes from Schwartz approximate identities and
complex-phase dual tests, not an assumed operator lower bound. -/
theorem actualBlowup_operator_sandwich {α s γ R a b C:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (hR:0<R)(hR1:R≤1)(ha:0≤a)(hb:0≤b)(hC:0≤C)
    {U:Set ℝ}(hU:IsOpen U)(c:ℝ)(hc:c∈U)(hBall:closedBall c R⊆U)
    (p:Bool){D:ℝ→ℝ}(hD:Integrable D)(hDp:∀x,0≤D x)
    (hTrunc:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t r‖≤D r)
    (P A:ℝ→ℝ)(hP:IntegrableOn P (Ioc 0 R))(hA:IntegrableOn A (Ioc 0 R))
    (hP0:∀r∈Ioc 0 R,0≤P r)(hA0:∀r∈Ioc 0 R,0≤A r)
    (hNear:∀t∈Icc (0:ℝ) 1,∀r∈Ioc 0 R,‖actualFractionalKernel α s γ 0 0 t r‖≤A r+b*P r)
    (hFar:∀t:ℝ,|t|≤1→∀x:ℝ,R≤|x|→‖actualFractionalKernel α s γ 0 0 t x‖≤C*actualBlowupAwayShape α x)
    (hLower:∀r∈Ioc 0 R,a*P r≤‖actualFractionalKernel α s γ 0 0 1 r‖):
    actualBlowupNorm α s γ U p<⊤ ∧
      2*a*(∫r in Ioc (0:ℝ) R,P r)≤(actualBlowupNorm α s γ U p).toReal ∧
      (actualBlowupNorm α s γ U p).toReal≤
        2*(∫r in Ioc (0:ℝ) R,A r)+2*b*(∫r in Ioc (0:ℝ) R,P r)+C*(∫r,actualBlowupAwayShape α r):=by
  let B:=fun r=>A r+b*P r
  have hB:IntegrableOn B (Ioc 0 R):=hA.add (hP.const_mul b)
  have hB0:∀r∈Ioc (0:ℝ) R,0≤B r:=fun r hr=>add_nonneg (hA0 r hr) (mul_nonneg hb (hP0 r hr))
  obtain ⟨hBi,hBe⟩:=actualBlowupEvenNear_integral hB
  let E:=fun x=>actualBlowupEvenNear R B x+C*actualBlowupAwayShape α x
  have hEi:Integrable E:=hBi.add ((actualBlowupAwayShape_integrable hα).const_mul C)
  have hE0(x:ℝ):0≤E x:=add_nonneg (actualBlowupEvenNear_nonneg hB0 x) (mul_nonneg hC (actualBlowupAwayShape_nonneg α x))
  have hEe:(∫x,E x)=2*(∫r in Ioc (0:ℝ) R,A r)+2*b*(∫r in Ioc (0:ℝ) R,P r)+C*(∫r,actualBlowupAwayShape α r):=by
    unfold E
    rw [integral_add hBi ((actualBlowupAwayShape_integrable hα).const_mul C),hBe,integral_const_mul]
    unfold B
    rw [integral_add hA (hP.const_mul b),integral_const_mul]
    ring
  have hFull:∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x‖≤E x:=by
    intro t ht x hx
    by_cases hX:R≤|x|
    · exact (hFar t ht x hX).trans (le_add_of_nonneg_left (actualBlowupEvenNear_nonneg hB0 x))
    · have hr:0< |x|:=abs_pos.mpr hx
      have hrR:|x|≤R:=(lt_of_not_ge hX).le
      have hEq:‖actualFractionalKernel α s γ 0 0 t x‖=‖actualFractionalKernel α s γ 0 0 |t| |x|‖:=by
        have he:actualFractionalKernel α s γ 0 0 t x=actualFractionalKernel α s γ 0 0 t |x|:=by
          rcases le_total 0 x with h|h
          · simp [abs_of_nonneg h]
          · simp [abs_of_nonpos h,actualFractionalKernel_even]
        rw [he]
        rcases le_total 0 t with h|h
        · rw [abs_of_nonneg h]
        · have H:=actualKernel_time_conj hα hα1 hs (neg_nonneg.mpr h) hr (hrR.trans hR1) γ 0 0
          rw [neg_neg] at H
          rw [abs_of_nonpos h,H,Complex.norm_conj]
      rw [hEq]
      exact (hNear |t| ⟨abs_nonneg _,ht⟩ |x| ⟨hr,hrR⟩).trans (by
        unfold E
        rw [actualBlowupEvenNear_eq hr hrR]
        exact le_add_of_nonneg_right (mul_nonneg hC (actualBlowupAwayShape_nonneg α x)))
  have hUpper:=actualBlowupNorm_upper hα hα1 hs U p hD hDp hEi hE0 hTrunc hFull
  have hFin:actualBlowupNorm α s γ U p<⊤:=hUpper.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hFin,?_,(ENNReal.toReal_le_of_le_ofReal (integral_nonneg hE0) hUpper).trans_eq hEe⟩
  let K:=actualFractionalKernel α s γ 0 0 1
  have hK:Integrable K:=actualBlowup_fixed_kernel_integrable hα hα1 hs hEi hE0 (hFull 1 (by norm_num))
  let Q:=fun r=>a*P r
  have hQ:IntegrableOn Q (Ioc 0 R):=hP.const_mul a
  have hQ0:∀r∈Ioc (0:ℝ) R,0≤Q r:=fun r hr=>mul_nonneg ha (hP0 r hr)
  have hQbound(x:ℝ):actualBlowupEvenNear R Q x≤‖K x‖:=by
    by_cases h: R< |x|∨x=0
    · rw [actualBlowupEvenNear_zero h];exact norm_nonneg _
    · have hr:0< |x|:=abs_pos.mpr (fun hx=>h (Or.inr hx))
      have hrR:|x|≤R:=le_of_not_gt fun hR=>h (Or.inl hR)
      rw [actualBlowupEvenNear_eq hr hrR]
      have he:K x=K |x|:=by
        unfold K
        rcases le_total 0 x with h|h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h,actualFractionalKernel_even]
      rw [he]
      exact hLower |x| ⟨hr,hrR⟩
  have hNon:0≤2*a*(∫r in Ioc (0:ℝ) R,P r):=by
    apply mul_nonneg (by positivity)
    exact setIntegral_nonneg measurableSet_Ioc hP0
  have hLow : ENNReal.ofReal (2*a*(∫r in Ioc (0:ℝ) R,P r))≤actualBlowupNorm α s γ U p:=by
    cases p
    · obtain ⟨hI,hEq⟩:=actualBlowupEvenNear_shift_integral hU.measurableSet hBall hQ
      have hM:(∫x in U,actualBlowupEvenNear R Q (x-c))≤∫x in U,‖K (x-c)‖:=
        setIntegral_mono_on hI.integrableOn (hK.comp_sub_right c).norm.integrableOn hU.measurableSet
          (fun x _=>hQbound (x-c))
      rw [hEq,show (∫r in Ioc (0:ℝ) R,Q r)=a*(∫r in Ioc (0:ℝ) R,P r) from integral_const_mul _ _] at hM
      refine (ENNReal.ofReal_le_ofReal (show 2*a*(∫r in Ioc (0:ℝ) R,P r)≤∫x in U,‖K (x-c)‖ from by simpa only [mul_assoc] using hM)).trans ?_
      exact actualBlowupNorm_one_lower hα hα1 hs U c hD hDp (hTrunc 1 (by norm_num)) hK
    · obtain ⟨hI,hEq⟩:=actualBlowupEvenNear_integral hQ
      have hM: (∫x,actualBlowupEvenNear R Q x)≤∫x,‖K x‖:=integral_mono hI hK.norm hQbound
      rw [hEq,show (∫r in Ioc (0:ℝ) R,Q r)=a*(∫r in Ioc (0:ℝ) R,P r) from integral_const_mul _ _] at hM
      refine (ENNReal.ofReal_le_ofReal (show 2*a*(∫r in Ioc (0:ℝ) R,P r)≤∫x,‖K x‖ from by simpa only [mul_assoc] using hM)).trans ?_
      exact actualBlowupNorm_infty_lower hα hα1 hs hU c hc hD hDp (hTrunc 1 (by norm_num)) hK
  have H:=ENNReal.toReal_mono hFin.ne hLow
  rwa [ENNReal.toReal_ofReal hNon] at H

end
end R532
