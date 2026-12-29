module
public import R532.Gliding.ShortTimePositiveInput

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem shortPositiveFinite_stationary_lower {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1/2)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃c>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteOutputConstant α s γ b (A^(-α)) ∧
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteInputConstant α s γ (A^(-α)) p:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  obtain ⟨d,hd,hL⟩:=shortStationary_finite_lower_mass hα hα1 hs hs1 hb0 hγ hκ
  obtain ⟨D,hD,hEnv⟩:=shortTime_finite_kernel_envelope hα hα1 hs (by linarith) hb hγ hκ
  let C:=max shortCutoffTestL1 2
  have hC:0<C:=shortCutoffTestL1_pos.trans_le (le_max_left _ _)
  refine ⟨d/C,div_pos hd hC,?_⟩
  filter_upwards [hL,hEnv,eventually_ge_atTop (1:ℝ)] with A hL hE hA
  obtain ⟨E,hE,hPos,hI,_,hB⟩:=hE
  have hA0:0<A:=zero_lt_one.trans_le hA
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos hA0 _
  have ht:|T| ≤T:=by rw [abs_of_pos hT]
  have ht1:|T| ≤1:=ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  let R:=A^(-(2:ℝ))
  have hR:0<R:=Real.rpow_pos_of_pos hA0 _
  have HO:=shortPositiveFiniteOutput_lower_kernel (γ:=γ) hα hα1 hs hb0 ht1 ⟨hT,le_rfl⟩ R
  have HI:=shortPositiveFiniteInput_lower_kernel hα hα1 hs (by linarith : s<1) hb hγ hκ hA ht hT E hE hPos hI (hB T ht) (p:=p) R hR
  have L:=hL
  change ENNReal.ofReal (d*shortFiniteRate α s γ b A)≤(∫⁻ r in Ioc 0 R,‖shortDiffKernel α s γ T r‖ₑ^b)^(1/b) at L
  have hC₀:ENNReal.ofReal C≠0:= (ENNReal.ofReal_pos.mpr hC).ne'
  have hEq:ENNReal.ofReal (d/C*shortFiniteRate α s γ b A)*ENNReal.ofReal C=
      ENNReal.ofReal (d*shortFiniteRate α s γ b A):=by
    rw [←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hd.le hC.le) (shortFiniteRate_pos hA0).le)]
    congr 1
    field_simp
  refine ⟨?_,?_⟩
  · have H:=L.trans HO
    apply (ENNReal.mul_le_mul_iff_left hC₀ ENNReal.ofReal_ne_top).mp
    rw [hEq]
    exact H.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity))
  · have H:=L.trans HI
    apply (ENNReal.mul_le_mul_iff_left hC₀ ENNReal.ofReal_ne_top).mp
    rw [hEq]
    exact H.trans (by rw [mul_comm (2:ℝ≥0∞)];exact mul_le_mul_of_nonneg_left (by rw [←ENNReal.ofReal_ofNat];exact ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity))

theorem shortPositiveFinite_averaged_lower {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hsH:1/2≤s)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃c>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteOutputConstant α s γ b (A^(-α)) ∧
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteInputConstant α s γ (A^(-α)) p:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  obtain ⟨c,hc,hL⟩:=shortAveraged_diff_lower (γ:=γ) hα hα1 hs hs1 hsH
  obtain ⟨d,hd,hMass⟩:=shortNear_lower_mass (α:=α) (s:=s) hb0 hγ hκ c hc
  obtain ⟨D,hD,hEnv⟩:=shortTime_finite_kernel_envelope hα hα1 hs hs1 hb hγ hκ
  let C:=max shortCutoffTestL1 2
  have hC:0<C:=shortCutoffTestL1_pos.trans_le (le_max_left _ _)
  refine ⟨d/C,div_pos hd hC,?_⟩
  filter_upwards [hL,hMass,hEnv,eventually_ge_atTop (1:ℝ)] with A hL hMass hE hA
  obtain ⟨E,hE,hPos,hI,_,hB⟩:=hE
  have hA0:0<A:=zero_lt_one.trans_le hA
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos hA0 _
  have ht:|T| ≤T:=by rw [abs_of_pos hT]
  have ht1:|T| ≤1:=ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  let R:=A^(-(2:ℝ))
  have hR:0<R:=Real.rpow_pos_of_pos hA0 _
  have HO:=shortPositiveFiniteOutput_lower_average hα hα1 hs hs1 hb hγ hκ hA R
  have HI:=shortPositiveFiniteInput_lower_average hα hα1 hs hs1 hb hγ hκ hA E hE hPos hI
    (fun x hx=>shortAvgDiffKernel_envelope hα hα1 hs hs1 hb hγ hκ hA E hPos hB hx) (p:=p) R hR
  have L:=hMass (shortAvgDiffKernel α s γ A) hL
  have hC₀:ENNReal.ofReal C≠0:= (ENNReal.ofReal_pos.mpr hC).ne'
  have hEq:ENNReal.ofReal (d/C*shortFiniteRate α s γ b A)*ENNReal.ofReal C=
      ENNReal.ofReal (d*shortFiniteRate α s γ b A):=by
    rw [←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hd.le hC.le) (shortFiniteRate_pos hA0).le)]
    congr 1
    field_simp
  refine ⟨?_,?_⟩
  · have H:=L.trans HO
    apply (ENNReal.mul_le_mul_iff_left hC₀ ENNReal.ofReal_ne_top).mp
    rw [hEq]
    exact H.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity))
  · have H:=L.trans HI
    apply (ENNReal.mul_le_mul_iff_left hC₀ ENNReal.ofReal_ne_top).mp
    rw [hEq]
    exact H.trans (by rw [mul_comm (2:ℝ≥0∞)];exact mul_le_mul_of_nonneg_left (by rw [←ENNReal.ofReal_ofNat];exact ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity))

theorem shortPositiveFinite_lower {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃c>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteOutputConstant α s γ b (A^(-α)) ∧
      ENNReal.ofReal (c*shortFiniteRate α s γ b A)≤shortPositiveFiniteInputConstant α s γ (A^(-α)) p:=by
  by_cases h:s<1/2
  · exact shortPositiveFinite_stationary_lower hα hα1 hs h hb hγ hκ
  · exact shortPositiveFinite_averaged_lower hα hα1 hs hs1 (le_of_not_gt h) hb hγ hκ


end
end R532
