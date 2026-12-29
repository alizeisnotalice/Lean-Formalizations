module
public import R532.Gliding.ShortTimeFarFinite

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem shortTimeNearEnvelope_integrable {α s γ A b:ℝ}(hA:Real.exp 1≤A)(hb:0<b)(hβ:1<b*γ)
    (hκ:actualKernelKappa α s=1/b):
    Integrable (fun x=>shortTimeNearEnvelope α s γ A x^b):=by
  have hA0:0<A:=(Real.exp_pos 1).trans_le hA
  have hR:0<1/A:=one_div_pos.mpr hA0
  obtain ⟨_,_,hD⟩:=shortSmallLogDensity_mass hβ
  have hI:IntegrableOn (shortSmallLogDensity (b*γ)) (Ioc 0 (1/A)):=
    (hD (1/A) hR (by simpa [one_div] using hA)).1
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
