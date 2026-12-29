module
public import R532.Gliding.ShortTimeFiniteConstants
public import R532.Gliding.ShortTimeInfinityUniform

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortFiniteRate_le_one {α s γ b A:ℝ}(hα:0<α)(hα1:α<1)(hb:0<b)(hγ:1<b*γ)(hA:1≤A):
    shortFiniteRate α s γ b A≤1:=by
  have hθ:0≤shortTimeTheta α s:=div_nonneg (le_max_right _ _) (by linarith)
  have hβ:1/b-γ≤0:=by have H:1/b<γ:=(div_lt_iff₀ hb).mpr (by simpa only [mul_comm γ b] using hγ);linarith
  have hExp:-α*shortTimeTheta α s≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) hθ
  unfold shortFiniteRate
  calc
    _≤1*(actualLogLevel 1 A)^(1/b-γ):=mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hA hExp) (Real.rpow_nonneg (actualLogLevel_pos 1 A).le _)
    _≤1:=by rw [one_mul];exact Real.rpow_le_one_of_one_le_of_nonpos (actualLogLevel_ge_one 1 A) hβ

theorem shortFiniteRate_antitone {α s γ b A B:ℝ}(hα:0<α)(hα1:α<1)(hb:0<b)(hγ:1<b*γ)(hA:1≤A)(hAB:A≤B):
    shortFiniteRate α s γ b B≤shortFiniteRate α s γ b A:=by
  have hθ:0≤shortTimeTheta α s:=div_nonneg (le_max_right _ _) (by linarith)
  have hβ:1/b-γ≤0:=by have H:1/b<γ:=(div_lt_iff₀ hb).mpr (by simpa only [mul_comm γ b] using hγ);linarith
  have hA0:0<A:=zero_lt_one.trans_le hA
  unfold shortFiniteRate
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hA0 hAB (mul_nonpos_of_nonpos_of_nonneg (by linarith) hθ))
    (Real.rpow_le_rpow_of_nonpos (actualLogLevel_pos 1 A) (shortTimeLogLevel_mono_nonneg hA0.le hAB) hβ)
    (Real.rpow_nonneg (actualLogLevel_pos 1 B).le _) (Real.rpow_nonneg hA0.le _)

/-- A common extension principle from eventual large frequency scales to every
physical time 0<T≤1/2, without treating the omitted compact range as asymptotic. -/
theorem shortFiniteRate_extend {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hb:0<b)(hγ:1<b*γ)
    (F:ℝ→ℝ≥0∞)(hF:Monotone F)(c C U:ℝ)(hc:0<c)(hC:0<C)(hU:0<U)
    (hUni:F 1≤ENNReal.ofReal U)
    (h:∀ᶠ A:ℝ in atTop,ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤F (A^(-α)) ∧ F (A^(-α))≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)):
    ∃c'>0,∃C'>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c'*shortFiniteRate α s γ b (T^(-1/α)))≤F T ∧
      F T≤ENNReal.ofReal (C'*shortFiniteRate α s γ b (T^(-1/α))):=by
  obtain ⟨A₀,hA₀⟩:=eventually_atTop.mp h
  let R:=max 1 A₀
  have hR:1≤R:=le_max_left _ _
  let w:=shortFiniteRate α s γ b R
  have hw:0<w:=shortFiniteRate_pos (zero_lt_one.trans_le hR)
  refine ⟨c*min 1 w,by positivity,max C (U/w),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro T hT hT₁
  let A:=T^(-1/α)
  have hA0:0<A:=Real.rpow_pos_of_pos hT _
  have hA:1≤A:=by
    unfold A
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  have hEq:A^(-α)=T:=by
    unfold A
    rw [←Real.rpow_mul hT.le,show (-1/α)*(-α)=1 by field_simp,Real.rpow_one]
  have hRate:0<shortFiniteRate α s γ b A:=shortFiniteRate_pos hA0
  change ENNReal.ofReal (c*min 1 w*shortFiniteRate α s γ b A)≤F T ∧ _
  by_cases hAR:R≤A
  · have H:=hA₀ A ((le_max_right _ _).trans hAR)
    rw [hEq] at H
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans H.1,H.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le).trans_eq (mul_one _)) hRate.le
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hRate.le
  · have hAR':A≤R:=(lt_of_not_ge hAR).le
    have hMono:R^(-α)≤A^(-α):=Real.rpow_le_rpow_of_nonpos hA0 hAR' (by linarith)
    rw [hEq] at hMono
    have H:=hA₀ R (le_max_right _ _)
    have hW:w≤shortFiniteRate α s γ b A:=shortFiniteRate_antitone hα hα1 hb hγ hA hAR'
    have hQ:shortFiniteRate α s γ b A≤1:=shortFiniteRate_le_one hα hα1 hb hγ hA
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans (H.1.trans (hF hMono)),
      ((hF (show T≤1 by linarith)).trans hUni).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · calc
        _≤c*min 1 w*1:=mul_le_mul_of_nonneg_left hQ (by positivity)
        _≤c*w:=by rw [mul_one];exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    · calc
        _=(U/w)*w:=by field_simp [hw.ne']
        _≤(U/w)*shortFiniteRate α s γ b A:=mul_le_mul_of_nonneg_left hW (by positivity)
        _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hRate.le

theorem actual_shortTime_finite_rate {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*shortFiniteRate α s γ b (T^(-1/α)))≤shortFiniteOutputConstant α s γ b T ∧
      shortFiniteOutputConstant α s γ b T≤ENNReal.ofReal (C*shortFiniteRate α s γ b (T^(-1/α))) ∧
      ENNReal.ofReal (c*shortFiniteRate α s γ b (T^(-1/α)))≤shortFiniteInputConstant α s γ T p ∧
      shortFiniteInputConstant α s γ T p≤ENNReal.ofReal (C*shortFiniteRate α s γ b (T^(-1/α))):=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hp:p≠0:=ENNReal.HolderConjugate.ne_zero p (ENNReal.ofReal b)
  obtain ⟨c,hc,hL⟩:=shortFinite_lower hα hα1 hs hs1 hb hγ hκ (p:=p)
  obtain ⟨C,hC,hU⟩:=shortFinite_upper hα hα1 hs hs1 hb hγ hκ (p:=p)
  obtain ⟨U,hU₀,hUni⟩:=shortFinite_uniform_constants hα hα1 hs hs1 hb hγ hκ (p:=p)
  have H:∀ᶠ A:ℝ in atTop,
      (ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortFiniteOutputConstant α s γ b (A^(-α)) ∧
        shortFiniteOutputConstant α s γ b (A^(-α))≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)) ∧
      (ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortFiniteInputConstant α s γ (A^(-α)) p ∧
        shortFiniteInputConstant α s γ (A^(-α)) p≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)):=by
    filter_upwards [hL,hU] with A hL hU
    have HH:=shortFinite_constants_bound hp _ hU
    exact ⟨⟨hL.1,HH.1⟩,⟨hL.2,HH.2⟩⟩
  obtain ⟨c₁,hc₁,C₁,hC₁,h₁⟩:=shortFiniteRate_extend hα hα1 hb0 hγ _ (shortFiniteOutputConstant_monotone α s γ b hb0) c C U hc hC hU₀ hUni.1 (H.mono (fun _ h=>h.1))
  obtain ⟨c₂,hc₂,C₂,hC₂,h₂⟩:=shortFiniteRate_extend hα hα1 hb0 hγ _ (shortFiniteInputConstant_monotone α s γ p) c C U hc hC hU₀ hUni.2 (H.mono (fun _ h=>h.2))
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro T hT hT₁
  have hR:0≤shortFiniteRate α s γ b (T^(-1/α)):=(shortFiniteRate_pos (Real.rpow_pos_of_pos hT _)).le
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)).trans (h₁ T hT hT₁).1,
    (h₁ T hT hT₁).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)),
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)).trans (h₂ T hT hT₁).1,
    (h₂ T hT hT₁).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hR))⟩

end
end R532
