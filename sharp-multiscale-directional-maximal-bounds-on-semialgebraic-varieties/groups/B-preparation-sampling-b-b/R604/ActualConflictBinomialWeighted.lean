module
public import R604.ActualConflictClippedCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflictCount_measurable {Ω:Type*}[MeasurableSpace Ω]{r:ℕ}
    (S:Set Ω)(hS:MeasurableSet S):
    Measurable (fun R:Fin r→Ω=>(conflictCount S R:ℝ≥0∞)):=by
  simp_rw [conflictCount_sum_indicator]
  exact Finset.measurable_sum _ (fun i _=>measurable_const.piecewise (hS.preimage (measurable_pi_apply i)) measurable_const)

theorem actual_conflict_binomial_one_plus_square {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ]{r:ℕ}(S:Set Ω)(hS:MeasurableSet S):
    (∫⁻R:Fin r→Ω,(1+(conflictCount S R:ℝ≥0∞))^2∂Measure.pi (fun _=>μ))≤
      1+3*(r:ℝ≥0∞)*μ S+((r:ℝ≥0∞)*μ S)^2:=by
  let K:=fun R:Fin r→Ω=>(conflictCount S R:ℝ≥0∞)
  have hK:Measurable K:=conflictCount_measurable S hS
  have hp:∀R:Fin r→Ω,(1+K R)^2=1+2*K R+(K R)^2:=by intro R;ring
  change (∫⁻R,(1+K R)^2∂Measure.pi (fun _=>μ))≤_
  simp_rw [hp]
  have H:Measurable (fun R:Fin r→Ω=>1+2*K R):=measurable_const.add (measurable_const.mul hK)
  rw [lintegral_add_left H,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ hK]
  obtain ⟨h1,h2⟩:=actual_conflict_binomial_moments μ (r:=r) S hS
  change (∫⁻R,K R∂Measure.pi (fun _=>μ))=_ at h1
  change (∫⁻R,(K R)^2∂Measure.pi (fun _=>μ))≤_ at h2
  rw [h1]
  apply (add_le_add le_rfl h2).trans_eq
  ring

theorem actual_conflict_binomial_weight {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ]{r:ℕ}(S:Set Ω)(hS:MeasurableSet S)
    (b:ℝ)(hb:0<b)(A:ℝ≥0∞)(hA:A≠⊤)(J:(Fin r→Ω)→ℝ≥0∞)
    (hJ:∀R,J R≤A*(1+(conflictCount S R:ℝ≥0∞))^2):
    (∫⁻R:Fin r→Ω,J R*(μ S)^b∂Measure.pi (fun _=>μ))≤
      A*((μ S)^b+3*(r:ℝ≥0∞)*(μ S)^(b+1)+(r:ℝ≥0∞)^2*(μ S)^(b+2)):=by
  by_cases hp:μ S=0
  · rw [hp]
    simp [ENNReal.zero_rpow_of_pos hb,ENNReal.zero_rpow_of_pos (by linarith:0<b+1),
        ENNReal.zero_rpow_of_pos (by linarith:0<b+2)]
  · have hP:μ S≠⊤:=measure_ne_top _ _
    have hPow:(μ S)^b≠⊤:=(ENNReal.rpow_lt_top_of_nonneg hb.le hP).ne
    have hBound:=lintegral_mono (μ:=Measure.pi (fun _:Fin r=>μ)) (fun R=>mul_le_mul' (hJ R) (le_rfl:(μ S)^b≤_))
    apply hBound.trans
    rw [lintegral_mul_const' _ _ hPow,lintegral_const_mul' _ _ hA]
    apply (mul_le_mul' (mul_le_mul' le_rfl (actual_conflict_binomial_one_plus_square μ S hS)) le_rfl).trans_eq
    rw [mul_assoc,add_mul,add_mul,one_mul]
    have H1:(μ S)*(μ S)^b=(μ S)^(b+1):=by rw [add_comm,ENNReal.rpow_add _ _ hp hP,ENNReal.rpow_one]
    have H2:(μ S)^2*(μ S)^b=(μ S)^(b+2):=by rw [add_comm,ENNReal.rpow_add _ _ hp hP];norm_num
    simp only [mul_pow,mul_assoc,H1,H2]

end
end R604
