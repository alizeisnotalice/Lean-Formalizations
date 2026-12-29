module
public import R532.Gliding.ShortTimeFiniteUpper

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem shortSmallLogDensity_integrable_one {β:ℝ}(hβ:1<β):
    IntegrableOn (shortSmallLogDensity β) (Ioc 0 1):=by
  let r:ℝ:=(Real.exp 1)⁻¹
  have hr:0<r:=inv_pos.mpr (Real.exp_pos 1)
  have hr1:r≤1:=inv_le_one_of_one_le₀ (Real.one_le_exp (by norm_num))
  obtain ⟨_,_,hD⟩:=shortSmallLogDensity_mass hβ
  have hI:IntegrableOn (shortSmallLogDensity β) (Ioc 0 r):=(hD r hr (by simp [r,one_div])).1
  have hC:ContinuousOn (shortSmallLogDensity β) (Icc r 1):=by
    unfold shortSmallLogDensity
    have H:ContinuousOn (fun z:ℝ=>1/z) (Icc r 1):=
      continuousOn_const.div continuousOn_id (fun z hz=>(hr.trans_le hz.1).ne')
    have hV:ContinuousOn (fun z:ℝ=>z⁻¹) (Icc r 1):=continuousOn_id.inv₀ (fun z hz=>(hr.trans_le hz.1).ne')
    have hL:ContinuousOn (fun z:ℝ=>actualLogLevel 1 (1/z)) (Icc r 1):=
      (actualLogLevel_smooth 1).continuous.comp_continuousOn H
    exact hV.mul (hL.rpow_const (fun z _=>Or.inl (actualLogLevel_pos 1 _).ne'))

  have hJ:IntegrableOn (shortSmallLogDensity β) (Ioc r 1):=hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hEq:Ioc (0:ℝ) 1=Ioc 0 r ∪ Ioc r 1:=by
    ext x
    simp only [mem_Ioc,mem_union]
    constructor
    · intro h
      by_cases hh:x≤r
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨lt_of_not_ge hh,h.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hr1⟩
      · exact ⟨hr.trans h.1,h.2⟩
  rw [hEq]
  exact hI.union hJ

theorem shortTimeNearEnvelope_integrable_all {α s γ A b:ℝ}(hA:1≤A)(hb:0<b)(hβ:1<b*γ)
    (hκ:actualKernelKappa α s=1/b):
    Integrable (fun x=>shortTimeNearEnvelope α s γ A x^b):=by
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hR:0<1/A:=one_div_pos.mpr hA0
  have hI:IntegrableOn (shortSmallLogDensity (b*γ)) (Ioc 0 (1/A)):=
    (shortSmallLogDensity_integrable_one hβ).mono_set (Ioc_subset_Ioc_right (one_div_le_one_div_of_le zero_lt_one hA |>.trans_eq (one_div_one)))
  let C:=A^(-α*shortTimeTheta α s*b)
  let P:ℝ→ℝ:=(Ioc 0 (1/A)).indicator (fun x=>C*shortSmallLogDensity (b*γ) x)
  have hPC:IntegrableOn (fun x=>C*shortSmallLogDensity (b*γ) x) (Ioc 0 (1/A)):=hI.const_mul C
  have hP:Integrable P:=hPC.integrable_indicator measurableSet_Ioc
  have H0 (x:ℝ)(hx:0≤x):shortTimeNearEnvelope α s γ A x^b=P x:=by
    by_cases h:0<x ∧ x≤1/A
    · have H:=shortTimeNearEnvelope_power (α:=α) (s:=s) (γ:=γ) hA0 hb hκ (x:=x) (by simpa [abs_of_nonneg hx] using h.1) (by simpa [abs_of_nonneg hx] using h.2)
      rw [abs_of_nonneg hx] at H
      exact H.trans (by unfold P C;rw [indicator_of_mem (show x∈Ioc 0 (1/A) from h)])
    · unfold shortTimeNearEnvelope P
      rw [abs_of_nonneg hx,if_neg h,Real.zero_rpow hb.ne',indicator_of_notMem (show x∉Ioc 0 (1/A) from h)]
  have H:∀x:ℝ,shortTimeNearEnvelope α s γ A x^b=P x+P (-x):=by
    intro x
    rcases le_total 0 x with h|h
    · have hneg:(-x)∉Ioc 0 (1/A):=fun H=>not_lt_of_ge (neg_nonpos.mpr h) H.1
      rw [H0 x h,show P (-x)=0 by unfold P;rw [indicator_of_notMem hneg],add_zero]
    · have hneg:x∉Ioc 0 (1/A):=fun H=>not_lt_of_ge h H.1
      have He:shortTimeNearEnvelope α s γ A x=shortTimeNearEnvelope α s γ A (-x):=by simp [shortTimeNearEnvelope]
      rw [He,H0 (-x) (neg_nonneg.mpr h),show P x=0 by unfold P;rw [indicator_of_notMem hneg],zero_add]
  exact (hP.add ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hP)).congr (ae_of_all _ (fun x=>(H x).symm))

end
end R532
