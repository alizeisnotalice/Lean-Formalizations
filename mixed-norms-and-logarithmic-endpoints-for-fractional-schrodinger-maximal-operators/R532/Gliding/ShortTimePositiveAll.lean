module
public import R532.Gliding.ShortTimePositiveLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortPositiveDifferenceMaximal_le (α T:ℝ)(f:GlideSchwartz)(x:ℝ):
    shortPositiveDifferenceMaximal α T f x≤shortDifferenceMaximal α T f x:=by
  unfold shortPositiveDifferenceMaximal shortDifferenceMaximal
  exact iSup_le (fun t=>le_iSup (fun t:{t:ℝ // |t|≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖) ⟨t.val,by rw [abs_of_pos t.property.1];exact t.property.2⟩)

theorem shortPositiveDifferenceMaximal_monotone (α:ℝ)(f:GlideSchwartz)(x:ℝ):Monotone (fun T=>shortPositiveDifferenceMaximal α T f x):=by
  intro T U h
  unfold shortPositiveDifferenceMaximal
  exact iSup_le (fun t=>le_iSup (fun t:{t:ℝ // 0<t ∧ t≤U}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖) ⟨t.val,t.property.1,t.property.2.trans h⟩)

theorem shortPositiveFiniteOutputConstant_le (α s γ b T:ℝ)(hb:0<b):shortPositiveFiniteOutputConstant α s γ b T≤shortFiniteOutputConstant α s γ b T:=by
  unfold shortPositiveFiniteOutputConstant shortFiniteOutputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortDifferenceFiniteNorm α T b g.val/eLpNorm (shortWeightedInput s γ g.val) 1 volume) f)
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceFiniteNorm shortDifferenceFiniteNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (shortPositiveDifferenceMaximal_le α T f.val x) hb.le)) (by positivity)

theorem shortPositiveFiniteInputConstant_le (α s γ T:ℝ)(p:ℝ≥0∞):shortPositiveFiniteInputConstant α s γ T p≤shortFiniteInputConstant α s γ T p:=by
  unfold shortPositiveFiniteInputConstant shortFiniteInputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortDifferenceInfinityNorm α T g.val/eLpNorm (shortWeightedInput s γ g.val) p volume) f)
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceInfinityNorm shortDifferenceInfinityNorm
  exact essSup_mono_ae (ae_of_all _ (fun x=>shortPositiveDifferenceMaximal_le α T f.val x))
    (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩

theorem shortPositiveFiniteOutputConstant_monotone (α s γ b:ℝ)(hb:0<b):Monotone (shortPositiveFiniteOutputConstant α s γ b):=by
  intro T U h
  unfold shortPositiveFiniteOutputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortPositiveDifferenceFiniteNorm α U b g.val/eLpNorm (shortWeightedInput s γ g.val) 1 volume) f)
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceFiniteNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (shortPositiveDifferenceMaximal_monotone α f.val x h) hb.le)) (by positivity)

theorem shortPositiveFiniteInputConstant_monotone (α s γ:ℝ)(p:ℝ≥0∞):Monotone (fun T=>shortPositiveFiniteInputConstant α s γ T p):=by
  intro T U h
  unfold shortPositiveFiniteInputConstant
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g:{g:GlideSchwartz // g≠0}=>shortPositiveDifferenceInfinityNorm α U g.val/eLpNorm (shortWeightedInput s γ g.val) p volume) f)
  apply ENNReal.div_le_div_right
  unfold shortPositiveDifferenceInfinityNorm
  exact essSup_mono_ae (ae_of_all _ (fun x=>shortPositiveDifferenceMaximal_monotone α f.val x h))
    (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩

theorem actual_shortTime_positive_finite_rate {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*shortFiniteRate α s γ b (T^(-1/α)))≤shortPositiveFiniteOutputConstant α s γ b T ∧
      shortPositiveFiniteOutputConstant α s γ b T≤ENNReal.ofReal (C*shortFiniteRate α s γ b (T^(-1/α))) ∧
      ENNReal.ofReal (c*shortFiniteRate α s γ b (T^(-1/α)))≤shortPositiveFiniteInputConstant α s γ T p ∧
      shortPositiveFiniteInputConstant α s γ T p≤ENNReal.ofReal (C*shortFiniteRate α s γ b (T^(-1/α))):=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hp:p≠0:=ENNReal.HolderConjugate.ne_zero p (ENNReal.ofReal b)
  obtain ⟨c,hc,hL⟩:=shortPositiveFinite_lower hα hα1 hs hs1 hb hγ hκ (p:=p)
  obtain ⟨C,hC,hU⟩:=shortFinite_upper hα hα1 hs hs1 hb hγ hκ (p:=p)
  obtain ⟨U,hU₀,hUni⟩:=shortFinite_uniform_constants hα hα1 hs hs1 hb hγ hκ (p:=p)
  have H:∀ᶠ A:ℝ in atTop,
      (ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteOutputConstant α s γ b (A^(-α)) ∧
        shortPositiveFiniteOutputConstant α s γ b (A^(-α))≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)) ∧
      (ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteInputConstant α s γ (A^(-α)) p ∧
        shortPositiveFiniteInputConstant α s γ (A^(-α)) p≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)):=by
    filter_upwards [hL,hU] with A hL hU
    have HH:=shortFinite_constants_bound hp _ hU
    exact ⟨⟨hL.1,(shortPositiveFiniteOutputConstant_le α s γ b _ hb0).trans HH.1⟩,⟨hL.2,(shortPositiveFiniteInputConstant_le α s γ _ p).trans HH.2⟩⟩
  obtain ⟨c₁,hc₁,C₁,hC₁,h₁⟩:=shortFiniteRate_extend hα hα1 hb0 hγ _ (shortPositiveFiniteOutputConstant_monotone α s γ b hb0) c C U hc hC hU₀ ((shortPositiveFiniteOutputConstant_le α s γ b 1 hb0).trans hUni.1) (H.mono (fun _ h=>h.1))
  obtain ⟨c₂,hc₂,C₂,hC₂,h₂⟩:=shortFiniteRate_extend hα hα1 hb0 hγ _ (shortPositiveFiniteInputConstant_monotone α s γ p) c C U hc hC hU₀ ((shortPositiveFiniteInputConstant_le α s γ 1 p).trans hUni.2) (H.mono (fun _ h=>h.2))
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro T hT hT₁
  have hR:0≤shortFiniteRate α s γ b (T^(-1/α)):=(shortFiniteRate_pos (Real.rpow_pos_of_pos hT _)).le
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)).trans (h₁ T hT hT₁).1,
    (h₁ T hT hT₁).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)),
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)).trans (h₂ T hT hT₁).1,
    (h₂ T hT hT₁).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hR))⟩

end
end R532
