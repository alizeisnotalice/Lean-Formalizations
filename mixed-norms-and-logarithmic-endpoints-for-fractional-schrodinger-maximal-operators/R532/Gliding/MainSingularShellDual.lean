module
public import R532.Gliding.MainSingularShellConvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def mainSingularCutKernel (α s γ t ε R:ℝ)(y:ℝ):ℂ:=
  (mainSingularShellCutoff ε R y:ℂ)*actualFractionalKernel α s γ 0 0 t (-y)

theorem mainSingularCutKernel_measurable {α s γ t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t|≤1)(ε R:ℝ):
    Measurable (mainSingularCutKernel α s γ t ε R):=by
  unfold mainSingularCutKernel
  exact (Complex.continuous_ofReal.measurable.comp (mainSingularShellCutoff_smooth ε R).continuous.measurable).mul
    ((mainSingularKernel_measurable (γ:=γ) hα hα1 hs ht).comp continuous_neg.measurable)

theorem mainSingularCutKernel_memLp {α s γ t ε R:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(ht:|t|≤1)
    (hε:0<ε)(hR:0<R)(p:ℝ≥0∞):MemLp (mainSingularCutKernel α s γ t ε R) p volume:=by
  obtain ⟨E,_,⟨C,hC,hB⟩,hK⟩:=actual_kernel_away_envelope hα hα1 hs hs1 γ 0 0 hε
  let P:=Icc (-2*R) (2*R)
  have hP:MeasurableSet P:=measurableSet_Icc
  have hPfin:volume P≠∞:=by unfold P;rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top
  have H:MemLp (P.indicator (fun _=>C)) p volume:=memLp_indicator_const p hP.nullMeasurableSet C (Or.inr hPfin)
  apply H.mono' (mainSingularCutKernel_measurable hα hα1 hs ht ε R).aestronglyMeasurable
  apply ae_of_all
  intro y
  by_cases hy:y∈P
  · rw [indicator_of_mem hy]
    by_cases hz:|y|≤ε
    · simp [mainSingularCutKernel,mainSingularShellCutoff_inner_zero hε hz,hC.le]
    · have HH:‖actualFractionalKernel α s γ 0 0 t (-y)‖≤C:=(hK t ht (-y) (by rw [abs_neg];exact le_of_not_ge hz)).trans (hB _).2
      unfold mainSingularCutKernel
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mainSingularShellCutoff_bounds ε R y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mainSingularShellCutoff_bounds ε R y).2).trans HH
  · have H':2*R≤|y|:=by
      by_cases h':y< -2*R
      · rw [abs_of_neg (by linarith)];linarith
      · exact (lt_of_not_ge (fun hh=>hy ⟨le_of_not_gt h',hh⟩)).le.trans (le_abs_self _)
    rw [indicator_of_notMem hy]
    simp [mainSingularCutKernel,mainSingularShellCutoff_outer_zero hR H']

theorem mainSingularCutKernel_shell_eq {α s γ t ε R r:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t|≤1)
    (hε:0<ε)(hR:0<R)(hr:2*ε≤r)(b:ℝ):
    let P:={y:ℝ|-y∈Ioc r R}
    (∫⁻ y in P,‖mainSingularCutKernel α s γ t ε R y‖ₑ^b)=
      ∫⁻ z in Ioc r R,‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b:=by
  dsimp only
  let P:={y:ℝ|-y∈Ioc r R}
  have hP:MeasurableSet P:=measurableSet_Ioc.preimage continuous_neg.measurable
  have hK:=mainSingularKernel_measurable (γ:=γ) hα hα1 hs ht
  calc
    _=(∫⁻ y in P,‖actualFractionalKernel α s γ 0 0 t (-y)‖ₑ^b):=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) hP] with y hy
      have hy':-y∈Ioc r R:=hy
      have hy0:0< -y:=(mul_pos (by norm_num) hε).trans_le hr |>.trans hy'.1
      have hyA:|y|= -y:=abs_of_neg (neg_pos.mp hy0)
      unfold mainSingularCutKernel
      rw [mainSingularShellCutoff_one hε hR (by rw [hyA];exact hr.trans hy'.1.le) (by rw [hyA];exact hy'.2),Complex.ofReal_one,one_mul]
    _=_:=(Measure.measurePreserving_neg (volume:Measure ℝ)).setLIntegral_comp_preimage measurableSet_Ioc (hK.eNorm.pow_const _)

theorem mainSingular_shell_dual_receiver {α s γ b t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hb:1≤b)(ht:|t|≤1)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]
    (C:ℝ)(hC:0<C)(H:∀g:GlideSchwartz,‖actualEndpointMultiplier α s γ 0 0 t 0 g‖ₑ≤ENNReal.ofReal C*eLpNorm g p volume)
    {r R:ℝ}(hr:0<r)(hR:0<R):
    (∫⁻ z in Ioc r R,‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b)≤(2*ENNReal.ofReal C)^b:=by
  let ε:=r/2
  have hε:0<ε:=by positivity
  have hεr:2*ε≤r:=by unfold ε;linarith
  let K:=mainSingularCutKernel α s γ t ε R
  have hK:=mainSingularCutKernel_measurable (γ:=γ) hα hα1 hs ht ε R
  have hMem:=mainSingularCutKernel_memLp (γ:=γ) hα hα1 hs hs1 ht hε hR (ENNReal.ofReal b)
  have hTest(g:GlideSchwartz):‖∫y,K y*g y‖ₑ≤ENNReal.ofReal C*eLpNorm g p volume:=by
    have H':=H (mainSingularShellProduct ε R hR g)
    rw [mainSingular_shell_convolution hα hα1 hs hs1 ht hε hR] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left (mainSingularShellProduct_norm ε R hR g p) (by positivity))
  let P:={y:ℝ|-y∈Ioc r R}
  have hEq:(∫⁻ y in P,‖K y‖ₑ^b)=∫⁻ z in Ioc r R,‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b:=
    mainSingularCutKernel_shell_eq (γ:=γ) hα hα1 hs ht hε hR hεr b
  rw [←hEq]
  rcases eq_or_lt_of_le hb with h|h
  · have hbEq:b=1:=h.symm
    have hpEq:p=∞:=by
      haveI:ENNReal.HolderConjugate (ENNReal.ofReal b) ∞:=by rw [hbEq,ENNReal.ofReal_one];infer_instance
      exact ENNReal.HolderConjugate.unique (ENNReal.ofReal b) p ∞
    have hInt:Integrable K:=by rw [hbEq,ENNReal.ofReal_one] at hMem;exact memLp_one_iff_integrable.mp hMem
    have hP:MeasurableSet P:=measurableSet_Ioc.preimage continuous_neg.measurable
    have hSub:P⊆Icc (-R) R:=by
      intro y hy
      have hy':-y∈Ioc r R:=hy
      exact ⟨by linarith [hy'.2],by linarith [hy'.1]⟩
    have HH:=shortDual_infty_restricted hK hInt R hR hP hSub (ENNReal.ofReal C) (by simpa only [hpEq] using hTest)
    simpa only [hbEq,ENNReal.rpow_one] using HH
  · have HH:=shortDual_finite_exact hK h hMem (ENNReal.ofReal C) hTest
    have hb0:0<b:=zero_lt_one.trans_le hb
    have HB:=ENNReal.rpow_le_rpow HH hb0.le
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hb0.ne',ENNReal.rpow_one] at HB
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (HB.trans
      (ENNReal.rpow_le_rpow (le_mul_of_one_le_left (by positivity) (by norm_num)) hb0.le))

theorem mainSingular_strict_input {α b γ:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]{U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)
    (H:actualMixedWeakBound α (shortRatesEndpointCritical α b) γ 0 0 p ∞ U):
    1<b*γ:=by
  let s:=shortRatesEndpointCritical α b
  obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hp:1≤p:=ENNReal.HolderConjugate.one_le p (ENNReal.ofReal b)
  have hγ:0≤γ:=actualMixed_necessary_critical_log hα hα1 hp hU hne (by rw [mainSingularCritical_eq_input hα hb];exact H)
  by_contra! hβ
  obtain ⟨c,hc⟩:=hne
  obtain ⟨t,ht,R',hR'0,hR',hMass⟩:=mainSingular_kernel_shell_large hα hα1 hs hs1 hγ (zero_lt_one.trans_le hb) hβ hκ (R:=1) zero_lt_one
  obtain ⟨C,hC,hPoint⟩:=mainSingularWeak_point hα hs ht hU H
  have hB(g:GlideSchwartz):‖actualEndpointMultiplier α s γ 0 0 t 0 g‖ₑ≤ENNReal.ofReal C*eLpNorm g p volume:=by
    have h:=hPoint (g.compSubConstCLM ℂ c) c hc
    rw [actualMixedInput_translate_evolution,sub_self,actualMixedInput_translate_norm] at h
    exact h
  let M:ℝ:=(2*C)^b+1
  have hM:0<M:=by positivity
  obtain ⟨r,hr,hr',hLower⟩:=hMass M hM
  have hUpper:=mainSingular_shell_dual_receiver hα hα1 hs hs1 hb ht C hC hB hr hR'0
  have hE:=hLower.trans hUpper
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hb)] at hE
  have H':M≤(2*C)^b:=(ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by positivity) _)).mp hE
  unfold M at H'
  linarith

end
end R532
