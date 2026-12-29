module
public import R532.Gliding.ShortTimePositiveAll

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortPositiveTimeInfinityConstant (α γ T:ℝ):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},
    shortPositiveDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖

theorem shortPositiveTimeInfinityConstant_le (α γ T:ℝ):
    shortPositiveTimeInfinityConstant α γ T≤shortTimeInfinityConstant α γ T:=by
  let G:=fun f:{f:GlideSchwartz // f≠0}=>shortDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  let H:=fun f:{f:GlideSchwartz // f≠0}=>shortPositiveDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  change (⨆f,H f)≤⨆f,G f
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup G f)
  unfold H G
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceInfinityNorm shortDifferenceInfinityNorm
  exact essSup_mono_ae (ae_of_all _ (fun x=>shortPositiveDifferenceMaximal_le α T f.val x))
    (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩

theorem shortPositiveTimeInfinityConstant_monotone (α γ:ℝ):Monotone (shortPositiveTimeInfinityConstant α γ):=by
  intro T U h
  let G:=fun f:{f:GlideSchwartz // f≠0}=>shortPositiveDifferenceInfinityNorm α U f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  let H:=fun f:{f:GlideSchwartz // f≠0}=>shortPositiveDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  change (⨆f,H f)≤⨆f,G f
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup G f)
  unfold H G
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceInfinityNorm
  exact essSup_mono_ae (ae_of_all _ (fun x=>shortPositiveDifferenceMaximal_monotone α f.val x h))
    (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩

theorem shortPositiveTimeInfinityConstant_asymptotic {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃c>0,∃C>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (c*(actualLogLevel 1 A)^(1-γ))≤shortPositiveTimeInfinityConstant α γ (A^(-α)) ∧
      shortPositiveTimeInfinityConstant α γ (A^(-α))≤ENNReal.ofReal (C*(actualLogLevel 1 A)^(1-γ)):=by
  obtain ⟨_,_,C,hC,hU⟩:=shortTimeInfinityConstant_asymptotic hα hγ
  obtain ⟨c,hc,K,hK,hL⟩:=shortDifferenceInfinity_lower hα hγ
  refine ⟨c/K,by positivity,C,hC,?_⟩
  filter_upwards [hU,hL] with A hU hL
  obtain ⟨f,t,ht,ht',hNorm,hObs,_⟩:=hL
  let Q:= (actualLogLevel 1 A)^(1-γ)
  have hQ:0<Q:=Real.rpow_pos_of_pos (actualLogLevel_pos 1 A) _
  have hf:f≠0:=by
    intro h
    rw [h] at hObs
    have H:shortDifferenceObserve α t (0:GlideSchwartz) 0=0:=by rw [shortDifferenceObserve_integral];simp
    rw [H,norm_zero] at hObs
    exact (not_le_of_gt (mul_pos hc hQ)) hObs
  have hN:=shortWeightedInput_nonzero (s:=1) (γ:=γ) hf
  let G: {f:GlideSchwartz // f≠0}→ℝ≥0∞ := fun u=>
    shortPositiveDifferenceInfinityNorm α (A^(-α)) u.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ u.val).toLp 1‖
  let u:{f:GlideSchwartz // f≠0}:=⟨f,hf⟩
  have hLower:ENNReal.ofReal (c*Q)≤shortPositiveDifferenceInfinityNorm α (A^(-α)) f:=
    (ENNReal.ofReal_le_ofReal hObs).trans (shortPositiveDifferenceInfinity_point ⟨ht,ht'⟩ f 0)
  change ENNReal.ofReal ((c/K)*Q)≤(⨆u,G u) ∧ _
  exact ⟨(show ENNReal.ofReal ((c/K)*Q)≤G u from shortRatio_lower hN hK hc hQ hNorm hLower).trans (le_iSup G u),
    (shortPositiveTimeInfinityConstant_le α γ _).trans hU.2⟩

theorem actual_shortTime_positive_infinity_rate {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ):
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*(actualLogLevel 1 (T^(-1/α)))^(1-γ))≤shortPositiveTimeInfinityConstant α γ T ∧
      shortPositiveTimeInfinityConstant α γ T≤ENNReal.ofReal (C*(actualLogLevel 1 (T^(-1/α)))^(1-γ)):=by
  obtain ⟨c,hc,C,hC,h⟩:=shortPositiveTimeInfinityConstant_asymptotic hα hγ
  obtain ⟨U,hU,hUni⟩:=shortTimeInfinityConstant_uniform (α:=α) hγ
  have hR (A:ℝ)(hA:0<A):shortFiniteRate α 1 γ 1 A=(actualLogLevel 1 A)^(1-γ):=by
    unfold shortFiniteRate shortTimeTheta
    rw [max_eq_right (by norm_num:1/2-(1:ℝ)≤0),zero_div,mul_zero,Real.rpow_zero,one_mul,one_div_one]
  have H:∀ᶠ A:ℝ in atTop,
    ENNReal.ofReal (c*shortFiniteRate α 1 γ 1 A)≤shortPositiveTimeInfinityConstant α γ (A^(-α)) ∧
    shortPositiveTimeInfinityConstant α γ (A^(-α))≤ENNReal.ofReal (C*shortFiniteRate α 1 γ 1 A):=by
    filter_upwards [h,eventually_ge_atTop (1:ℝ)] with A h hA
    rw [hR A (zero_lt_one.trans_le hA)]
    exact h
  obtain ⟨c',hc',C',hC',h'⟩:=shortFiniteRate_extend (s:=1) (b:=1) hα hα1 (by norm_num) (by simpa only [one_mul] using hγ)
    _ (shortPositiveTimeInfinityConstant_monotone α γ) c C U hc hC hU ((shortPositiveTimeInfinityConstant_le α γ 1).trans (hUni 1)) H
  refine ⟨c',hc',C',hC',?_⟩
  intro T hT hT1
  have HH:=h' T hT hT1
  rw [hR _ (Real.rpow_pos_of_pos hT _)] at HH
  exact HH

end
end R532
