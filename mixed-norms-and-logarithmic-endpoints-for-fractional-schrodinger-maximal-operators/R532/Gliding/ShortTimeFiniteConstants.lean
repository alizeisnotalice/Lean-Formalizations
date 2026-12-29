module
public import R532.Gliding.ShortTimeFiniteEnvelopeAll
public import R532.Gliding.ShortTimeAveragedEndpoint

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortWeightedInput_ne_zero {f:GlideSchwartz}(hf:f≠0)(s γ:ℝ):shortWeightedInput s γ f≠0:=by
  intro h
  apply hf
  have H:=shortWeightedInverse s γ f
  rw [h,shortWeightedInput_zero] at H
  exact H.symm

theorem shortFinite_constants_bound {α s γ b T:ℝ}{p:ℝ≥0∞}(hp:p≠0)(B:ℝ≥0∞)
    (h:∀f:GlideSchwartz,shortDifferenceFiniteNorm α T b f≤B*eLpNorm (shortWeightedInput s γ f) 1 volume ∧
      shortDifferenceInfinityNorm α T f≤B*eLpNorm (shortWeightedInput s γ f) p volume):
    shortFiniteOutputConstant α s γ b T≤B ∧ shortFiniteInputConstant α s γ T p≤B:=by
  constructor
  · unfold shortFiniteOutputConstant
    apply iSup_le
    intro f
    have hD:=shortSchwartz_eLpNorm_pos (shortWeightedInput_ne_zero f.property s γ) (p:=1) one_ne_zero
    have hDtop: eLpNorm (shortWeightedInput s γ f.val) 1 volume≠∞:=((shortWeightedInput s γ f.val).memLp 1 one_ne_zero).eLpNorm_lt_top.ne
    exact (ENNReal.div_le_iff hD.ne' hDtop).mpr (h f.val).1
  · unfold shortFiniteInputConstant
    apply iSup_le
    intro f
    have hD:=shortSchwartz_eLpNorm_pos (shortWeightedInput_ne_zero f.property s γ) hp
    have hDtop: eLpNorm (shortWeightedInput s γ f.val) p volume≠∞:=((shortWeightedInput s γ f.val).memLp p hp).eLpNorm_lt_top.ne
    exact (ENNReal.div_le_iff hD.ne' hDtop).mpr (h f.val).2

theorem shortFinite_uniform_constants {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃U>0,shortFiniteOutputConstant α s γ b 1≤ENNReal.ofReal U ∧ shortFiniteInputConstant α s γ 1 p≤ENNReal.ofReal U:=by
  obtain ⟨E,hE,hPos,hI,hK⟩:=shortTime_finite_kernel_envelope_all hα hα1 hs hs1 hb hγ hκ 1 le_rfl
  have hb0:0<b:=zero_lt_one.trans_le hb
  let U:ℝ:=(∫x,E x^b)^(1/b)
  have hU:0≤U:=Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)) _
  refine ⟨U+1,by linarith,?_⟩
  apply shortFinite_constants_bound (ENNReal.HolderConjugate.ne_zero p (ENNReal.ofReal b))
  intro f
  constructor
  · have H:=shortEndpoint_Young_maximal hα hα1 hs hs1 hb hγ hκ (A:=1) le_rfl E hE hPos hK f
    rw [shortEndpoint_envelope_Lb hE hPos hb0 hI] at H
    have H':=ENNReal.rpow_le_rpow H (by positivity:0≤1/b)
    rw [Real.one_rpow,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)) (by positivity),←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith:U≤U+1)) (by positivity))
  · have H:=shortEndpoint_Holder_maximal hα hα1 hs hs1 hb hγ hκ (A:=1) le_rfl E hE hPos hK f (p:=p)
    rw [Real.one_rpow,shortFiniteEnvelope_norm hE hPos hb0 hI] at H
    exact H.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith:U≤U+1)) (by positivity))

theorem shortDifferenceMaximal_monotone (α:ℝ)(f:GlideSchwartz)(x:ℝ):Monotone (fun T=>shortDifferenceMaximal α T f x):=by
  intro T U h
  unfold shortDifferenceMaximal
  exact iSup_le (fun t=>le_iSup (fun t:{t:ℝ // |t|≤U}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖) ⟨t.val,t.property.trans h⟩)

theorem shortFiniteOutputConstant_monotone (α s γ b:ℝ)(hb:0<b):Monotone (shortFiniteOutputConstant α s γ b):=by
  intro T U h
  unfold shortFiniteOutputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortDifferenceFiniteNorm α U b g.val/eLpNorm (shortWeightedInput s γ g.val) 1 volume) f)
  apply ENNReal.div_le_div_right
  unfold shortDifferenceFiniteNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (shortDifferenceMaximal_monotone α f.val x h) hb.le)) (by positivity)

theorem shortFiniteInputConstant_monotone (α s γ:ℝ)(p:ℝ≥0∞):Monotone (fun T=>shortFiniteInputConstant α s γ T p):=by
  intro T U h
  unfold shortFiniteInputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortDifferenceInfinityNorm α U g.val/eLpNorm (shortWeightedInput s γ g.val) p volume) f)
  apply ENNReal.div_le_div_right
  unfold shortDifferenceInfinityNorm
  exact essSup_mono_ae (ae_of_all _ (fun x=>shortDifferenceMaximal_monotone α f.val x h))
    (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩

end
end R532
