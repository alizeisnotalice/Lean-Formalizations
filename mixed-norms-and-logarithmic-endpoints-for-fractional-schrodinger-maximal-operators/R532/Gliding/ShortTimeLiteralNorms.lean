module
public import R532.Gliding.ShortTimeEndpointLiteral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortDifferenceMaximal_measurable (α T:ℝ)(f:GlideSchwartz):Measurable (shortDifferenceMaximal α T f):=by
  let U:({t:ℝ // |t|≤T})→ℝ→ℝ≥0∞:=fun t x=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖
  have hC (t:{t:ℝ // |t|≤T}):Continuous (U t):=by
    have hD:Continuous (shortDifferenceObserve α t.val f):=(glideObserve_continuous α t.val f).sub f.continuous
    exact ENNReal.continuous_ofReal.comp hD.norm
  change Measurable (fun x=>⨆t,U t x)
  have H:LowerSemicontinuous (fun x=>⨆t,U t x):=lowerSemicontinuous_iSup (f:=U) (fun t=>(hC t).lowerSemicontinuous)
  exact H.measurable

theorem shortPositiveDifferenceMaximal_measurable (α T:ℝ)(f:GlideSchwartz):Measurable (shortPositiveDifferenceMaximal α T f):=by
  let U:({t:ℝ // 0<t ∧ t≤T})→ℝ→ℝ≥0∞:=fun t x=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖
  have hC (t:{t:ℝ // 0<t ∧ t≤T}):Continuous (U t):=by
    have hD:Continuous (shortDifferenceObserve α t.val f):=(glideObserve_continuous α t.val f).sub f.continuous
    exact ENNReal.continuous_ofReal.comp hD.norm
  change Measurable (fun x=>⨆t,U t x)
  have H:LowerSemicontinuous (fun x=>⨆t,U t x):=lowerSemicontinuous_iSup (f:=U) (fun t=>(hC t).lowerSemicontinuous)
  exact H.measurable

theorem shortDifferenceFiniteNorm_literal (α T:ℝ)(f:GlideSchwartz){b:ℝ}(hb:0<b):
    shortDifferenceFiniteNorm α T b f=eLpNorm (shortDifferenceMaximal α T f) (ENNReal.ofReal b) volume:=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top (shortDifferenceMaximal_measurable α T f).aestronglyMeasurable,ENNReal.toReal_ofReal hb.le]
  simp [shortDifferenceFiniteNorm]

theorem shortPositiveDifferenceFiniteNorm_literal (α T:ℝ)(f:GlideSchwartz){b:ℝ}(hb:0<b):
    shortPositiveDifferenceFiniteNorm α T b f=eLpNorm (shortPositiveDifferenceMaximal α T f) (ENNReal.ofReal b) volume:=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top (shortPositiveDifferenceMaximal_measurable α T f).aestronglyMeasurable,ENNReal.toReal_ofReal hb.le]
  simp [shortPositiveDifferenceFiniteNorm]

theorem shortDifferenceInfinityNorm_literal (α T:ℝ)(f:GlideSchwartz):
    shortDifferenceInfinityNorm α T f=eLpNorm (shortDifferenceMaximal α T f) ∞ volume:=by
  rw [eLpNorm_exponent_top (shortDifferenceMaximal_measurable α T f).aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
  simp [shortDifferenceInfinityNorm]

theorem shortPositiveDifferenceInfinityNorm_literal (α T:ℝ)(f:GlideSchwartz):
    shortPositiveDifferenceInfinityNorm α T f=eLpNorm (shortPositiveDifferenceMaximal α T f) ∞ volume:=by
  rw [eLpNorm_exponent_top (shortPositiveDifferenceMaximal_measurable α T f).aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
  simp [shortPositiveDifferenceInfinityNorm]

theorem shortTimeInfinityConstant_literal (α γ T:ℝ):
    shortTimeInfinityConstant α γ T=shortFiniteInputConstant α 1 γ T 1:=by
  unfold shortTimeInfinityConstant shortFiniteInputConstant
  congr 1
  funext f
  congr 1
  rw [SchwartzMap.norm_toLp_one,eLpNorm_one_eq_lintegral_eNorm (shortWeightedInput 1 γ f.val).continuous.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm (shortWeightedInput 1 γ f.val).integrable]

theorem shortPositiveTimeInfinityConstant_literal (α γ T:ℝ):
    shortPositiveTimeInfinityConstant α γ T=shortPositiveFiniteInputConstant α 1 γ T 1:=by
  unfold shortPositiveTimeInfinityConstant shortPositiveFiniteInputConstant
  congr 1
  funext f
  congr 1
  rw [SchwartzMap.norm_toLp_one,eLpNorm_one_eq_lintegral_eNorm (shortWeightedInput 1 γ f.val).continuous.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm (shortWeightedInput 1 γ f.val).integrable]

theorem shortRatesCritical_one_infty {α:ℝ}(hα:0<α):
    shortRatesCritical α 1 0=1:=by
  unfold shortRatesCritical
  have hP:(1-α/2)*1-(1-α)*0≤1:=by linarith
  have hF:α/2+(1-α)*1-0≤1:=by linarith
  rw [sub_zero,max_eq_left (max_le hP hF)]

theorem actual_shortTime_literal_infinity {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ):
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*(actualLogLevel 1 (T^(-1/α)))^(1-γ))≤shortPositiveFiniteInputConstant α 1 γ T 1 ∧
      shortPositiveFiniteInputConstant α 1 γ T 1≤shortFiniteInputConstant α 1 γ T 1 ∧
      shortFiniteInputConstant α 1 γ T 1≤ENNReal.ofReal (C*(actualLogLevel 1 (T^(-1/α)))^(1-γ)):=by
  obtain ⟨c,hc,_,_,hL⟩:=actual_shortTime_positive_infinity_rate hα hα1 hγ
  obtain ⟨_,_,C,hC,hU⟩:=actual_shortTime_infinity_rate hα hγ
  refine ⟨c,hc,C,hC,?_⟩
  intro T hT hT1
  have H:=hL T hT hT1
  have U:=hU T hT hT1
  rw [shortPositiveTimeInfinityConstant_literal] at H
  rw [shortTimeInfinityConstant_literal] at U
  exact ⟨H.1,shortPositiveFiniteInputConstant_le α 1 γ T 1,U.2⟩

end
end R532
