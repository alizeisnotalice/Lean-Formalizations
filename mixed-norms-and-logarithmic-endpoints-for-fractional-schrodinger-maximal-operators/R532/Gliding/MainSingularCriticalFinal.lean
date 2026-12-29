module
public import R532.Gliding.MainSingularDiagonalWeak

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularStrongBound_restrict {α s γ:ℝ}{p q:ℝ≥0∞}{U V:Set ℝ}(hUV:U⊆V)
    (H:mainSingularStrongBound α s γ p q V):mainSingularStrongBound α s γ p q U:=by
  obtain ⟨C,hC,hB⟩:=H
  refine ⟨C,hC,fun f=>?_⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)).trans (hB f)

theorem mainSingularWeakBound_restrict {α s γ κ τ:ℝ}{p q:ℝ≥0∞}{U V:Set ℝ}(hUV:U⊆V)
    (H:actualMixedWeakBound α s γ κ τ p q V):actualMixedWeakBound α s γ κ τ p q U:=by
  obtain ⟨C,hC,hB⟩:=H
  exact ⟨C,hC,fun f E hE hEU hE0 hEf ell hell hL=>hB f E hE (hEU.trans hUV) hE0 hEf ell hell hL⟩

/-- Original Theorem 1.2 singular-output endpoint, including q=1 on
every nonempty open output domain, with the precise strong threshold. -/
theorem actual_main_singular_output_critical {α b γ:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    mainSingularStrongBound α (actualMixedCriticalOrder α 1 (ENNReal.ofReal b)) γ 1 (ENNReal.ofReal b) U ↔ 1/b<γ:=by
  rw [mainSingularCritical_eq_output hα hb]
  obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hb0:0<b:=zero_lt_one.trans_le hb
  constructor
  · intro H
    apply (div_lt_iff₀ hb0).mpr
    simpa only [mul_comm γ b] using mainSingular_strict_output hα hα1 hb hU hne H
  · intro h
    have H:1<b*γ:=by simpa only [mul_comm b γ] using (div_lt_iff₀ hb0).mp h
    exact mainSingularStrongBound_restrict (subset_univ U) (mainSingular_output_upper hα hα1 hs hs1 hb H hκ)

/-- Original p=1,1<q<∞ weak critical line, precisely γ≥0. -/
theorem actual_main_singular_output_weak_critical {α b γ:ℝ}(hα:0<α)(hα1:α<1)(hb:1<b)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    actualMixedWeakBound α (actualMixedCriticalOrder α 1 (ENNReal.ofReal b)) γ 0 0 1 (ENNReal.ofReal b) U ↔ 0≤γ:=by
  constructor
  · exact actualMixed_necessary_critical_log hα hα1 le_rfl hU hne
  · intro hγ
    rw [mainSingularCritical_eq_output hα hb.le]
    obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb.le
    exact mainSingularWeakBound_restrict (subset_univ U) (mainSingularWeak_output_upper hα hα1 hs hs1 hb hγ hκ)

/-- For q=∞ with conjugate finite b, both local strong and weak estimates
have precisely the same strict logarithmic threshold. -/
theorem actual_main_singular_input_critical {α b γ:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]{U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainSingularStrongBound α (actualMixedCriticalOrder α p ∞) γ p ∞ U ↔ 1/b<γ) ∧
    (actualMixedWeakBound α (actualMixedCriticalOrder α p ∞) γ 0 0 p ∞ U ↔ 1/b<γ):=by
  rw [mainSingularCritical_eq_input hα hb]
  obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hStrong(h:1/b<γ):mainSingularStrongBound α (shortRatesEndpointCritical α b) γ p ∞ U:=by
    have H:1<b*γ:=by simpa only [mul_comm b γ] using (div_lt_iff₀ hb0).mp h
    exact mainSingularStrongBound_restrict (subset_univ U) (mainSingular_input_upper hα hα1 hs hs1 hb H hκ)
  have hWeak(H:actualMixedWeakBound α (shortRatesEndpointCritical α b) γ 0 0 p ∞ U):1/b<γ:=by
    apply (div_lt_iff₀ hb0).mpr
    simpa only [mul_comm γ b] using mainSingular_strict_input hα hα1 hb hU hne H
  exact ⟨⟨fun H=>hWeak (mainSingularWeak_of_strong_infty hα hs H),hStrong⟩,⟨hWeak,fun h=>mainSingularWeak_of_strong_infty hα hs (hStrong h)⟩⟩

theorem mainSingularCritical_one_infty {α:ℝ}(hα:0<α):actualMixedCriticalOrder α 1 ∞=1:=by
  unfold actualMixedCriticalOrder actualMixedD actualMixedP actualMixedF
  have h₁:(1/(1:ℝ≥0∞)).toReal=1:=by norm_num
  have h₀:(1/(∞:ℝ≥0∞)).toReal=0:=by simp
  rw [h₁,h₀]
  exact shortRatesCritical_one_infty hα

theorem actual_main_singular_infty_critical {α γ:ℝ}(hα:0<α)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainSingularStrongBound α (actualMixedCriticalOrder α 1 ∞) γ 1 ∞ U ↔ 1<γ) ∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α 1 ∞) γ 0 0 1 ∞ U ↔ 1<γ):=by
  rw [mainSingularCritical_one_infty hα]
  have hStrong(h:1<γ):mainSingularStrongBound α 1 γ 1 ∞ U:=
    mainSingularStrongBound_restrict (subset_univ U) (mainSingular_infty_upper hα h)
  exact ⟨⟨fun H=>mainSingular_strict_infty hα hU hne (mainSingularWeak_of_strong_infty hα zero_lt_one H),hStrong⟩,
    ⟨mainSingular_strict_infty hα hU hne,fun h=>mainSingularWeak_of_strong_infty hα zero_lt_one (hStrong h)⟩⟩

/-- The manuscript explicitly leaves 0<γ≤1 weak type at (1,1) open;
only the two proved ranges are asserted here. -/
theorem actual_main_singular_diagonal_weak_critical {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (γ≤0→¬actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U) ∧
      (1<γ→actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U):=by
  rw [mainSingularCritical_one_one hα]
  refine ⟨fun h=>mainSingularWeak_diagonal_fail hα hα1 h hU hne,?_⟩
  intro h
  have HE:shortRatesEndpointCritical α 1=α/2:=by unfold shortRatesEndpointCritical;rw [one_div_one,sub_self,mul_zero,zero_add,max_eq_right (by positivity)]
  have hs:0<α/2:=by positivity
  have hs1:α/2<1:=by linarith
  have hκ:actualKernelKappa α (α/2)=1/1:=by
    have H:=(shortRatesEndpointCritical_properties hα hα1 (b:=1) le_rfl).2.2
    rw [HE] at H;exact H
  have H:=mainSingular_output_upper hα hα1 hs hs1 (b:=1) le_rfl (by simpa only [one_mul] using h) hκ
  have H':=mainSingularWeak_of_strong_finite hα hs zero_lt_one (mainSingularStrongBound_restrict (subset_univ U) H)
  simpa only [ENNReal.ofReal_one] using H'

end
end R532
