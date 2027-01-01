module
public import R604.ActualInterpolationAbstractPower
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_interp_split_distribution {X:Type*}[MeasurableSpace X](μ:Measure X)
    {U H J:X→ℝ≥0∞}(hsub:U≤ᵐ[μ]fun x=>H x+J x)(hj:AEMeasurable J μ)
    {t A B:ℝ}(ht:0<t)(hA:0<A)(hB:0<B)(highMass lowMass:ℝ≥0∞)
    (hW:ENNReal.ofReal (t/2)*μ {x|ENNReal.ofReal (t/2)<H x}≤ENNReal.ofReal A*highMass)
    (hS:(∫⁻x,(J x)^2∂μ)≤ENNReal.ofReal B^2*lowMass):
    μ {x|ENNReal.ofReal t<U x}≤ENNReal.ofReal (2*A)/ENNReal.ofReal t*highMass+
      ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2*lowMass:=by
  let c:=ENNReal.ofReal (t/2)
  have hc:c≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcf:c≠⊤:=ENNReal.ofReal_ne_top
  have h2: c+c=ENNReal.ofReal t:=by unfold c;rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
  have hSet:{x|ENNReal.ofReal t<U x}≤ᵐ[μ] ({x|c<H x}∪{x|c<J x}):=by
    filter_upwards [hsub] with x hx
    intro hX
    change ENNReal.ofReal t<U x at hX
    by_contra hn
    have HH:¬c<H x∧¬c<J x:=by simpa only [mem_union,mem_setOf_eq,not_or] using hn
    have h:=hx.trans (add_le_add (le_of_not_gt HH.1) (le_of_not_gt HH.2))
    rw [h2] at h;exact not_le_of_gt hX h
  apply (measure_mono_ae hSet).trans
  apply (measure_union_le _ _).trans
  apply add_le_add
  · have HW:μ {x|c<H x}≤(ENNReal.ofReal A*highMass)/c:=
      (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hcf)).mpr (by simpa [mul_comm] using hW)
    apply HW.trans_eq
    have H:ENNReal.ofReal A/c=ENNReal.ofReal (2*A)/ENNReal.ofReal t:=by
      unfold c
      rw [←ENNReal.ofReal_div_of_pos (by positivity:t/2>0),←ENNReal.ofReal_div_of_pos ht]
      congr 1;ring
    simp only [div_eq_mul_inv] at *
    rw [←H]
    ac_rfl
  · have hCheb:=mul_meas_ge_le_lintegral₀ (hj.pow_const 2) (c^2)
    have hSub:{x|c<J x}⊆{x|c^2≤(J x)^2}:=by intro x hx;change c<J x at hx;change c^2≤(J x)^2;exact pow_le_pow_left' hx.le _
    have H: c^2*μ {x|c<J x}≤ENNReal.ofReal B^2*lowMass:=
      ((mul_le_mul' le_rfl (measure_mono hSub)).trans hCheb).trans hS
    have hCheb':μ {x|c<J x}≤(ENNReal.ofReal B^2*lowMass)/c^2:=
      (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hc)) (Or.inl (ENNReal.pow_ne_top hcf))).mpr
        (by simpa [mul_comm] using H)
    apply hCheb'.trans_eq
    have hEq:ENNReal.ofReal B^2/c^2=ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2:=by
      unfold c
      rw [←ENNReal.ofReal_pow hB.le,←ENNReal.ofReal_pow (by positivity:0≤t/2),←ENNReal.ofReal_pow ht.le,
        ←ENNReal.ofReal_div_of_pos (by positivity:0<(t/2)^2),←ENNReal.ofReal_div_of_pos (by positivity:0<t^2)]
      congr 1;field_simp <;> norm_num
    simp only [div_eq_mul_inv] at *
    rw [←hEq];ac_rfl

/-- Complete quantitative Marcinkiewicz receiver for an operator already
known to have the literal weak L¹ and strong L² endpoint bounds and
a.e. subadditivity on the actual high/low truncation. -/
theorem actual_interp_operator_power {n:ℕ}(M:MaxOperator n)(A B p:ℝ)
    (hA:0<A)(hB:0<B)(hp:1<p)(hp2:p<2)
    (hWeak:∀g:Ambient n→ℂ,Measurable g→(∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤→
      ∀t>0,ENNReal.ofReal t*volume {x|ENNReal.ofReal t<M g x}≤ENNReal.ofReal A*(∫⁻x,ENNReal.ofReal ‖g x‖))
    (hStrong:∀g:Ambient n→ℂ,Measurable g→(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤→
      AEMeasurable (M g) volume∧(∫⁻x,(M g x)^2)≤(ENNReal.ofReal B)^2*(∫⁻x,ENNReal.ofReal (‖g x‖^2)))
    (hSub:∀g h:Ambient n→ℂ,Measurable g→Measurable h→
      (∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤→(∫⁻x,ENNReal.ofReal (‖h x‖^2))≠⊤→
        AEMeasurable (M (g+h)) volume∧(M (g+h)≤ᵐ[volume]fun x=>M g x+M h x))
    (f:Ambient n→ℂ)(hf:Measurable f)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≠⊤):
    AEMeasurable (M f) volume∧(∫⁻x,(M f x)^p)≤
      ENNReal.ofReal (actualInterpPowerConstant p*A^(2-p)*B^(2*p-2))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hFin:∀r>0,(∫⁻x,ENNReal.ofReal ‖interpolationHigh f r x‖)≠⊤∧
      (∫⁻x,ENNReal.ofReal (‖interpolationLow f r x‖^2))≠⊤:=by
    intro r hr
    exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
      (interpolationHigh_mass_bound hf hr hp),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
      (interpolationLow_mass_bound hf hr hp hp2)⟩
  have hMeas: AEMeasurable (M f) volume:=by
    have H:=(hSub _ _ (interpolationHigh_measurable hf 1) (interpolationLow_measurable hf 1)
      (hFin 1 zero_lt_one).1 (hFin 1 zero_lt_one).2).1
    rw [interpolationSplit_add] at H
    exact H
  refine ⟨hMeas,actual_interp_distribution_power volume hf hMeas hA hB hp hp2 ?_⟩
  intro t ht
  let r:=A/B^2*t
  have hr:0<r:=by dsimp [r];positivity
  let g:=interpolationHigh f r
  let h:=interpolationLow f r
  have hg:=interpolationHigh_measurable hf r
  have hh:=interpolationLow_measurable hf r
  have hfg:g+h=f:=interpolationSplit_add f r
  have HS:=(hSub g h hg hh (hFin r hr).1 (hFin r hr).2).2
  rw [hfg] at HS
  obtain ⟨hm,hS⟩:=hStrong h hh (hFin r hr).2
  exact actual_interp_split_distribution volume HS hm ht hA hB _ _
    (hWeak g hg (hFin r hr).1 (t/2) (by positivity)) hS
end
end R604
