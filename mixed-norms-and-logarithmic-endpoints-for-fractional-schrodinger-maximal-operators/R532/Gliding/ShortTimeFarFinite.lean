module
public import R532.Gliding.ShortTimeFarKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortTimeFarEnvelope (α s ε γ A x:ℝ):ℝ:=
  if 1/A< |x| then A^(1-s)/(actualLogLevel 1 A)^γ*(A*|x|) ^(-1-(α-s-ε)) else 0

theorem shortTimeFarEnvelope_nonneg {α s ε γ A:ℝ}(hA:0<A)(x:ℝ):0≤shortTimeFarEnvelope α s ε γ A x:=by
  unfold shortTimeFarEnvelope
  split
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (actualLogLevel_pos 1 A).le _)) (Real.rpow_nonneg (by positivity) _)
  · exact le_rfl

theorem shortTimeFarEnvelope_power {α s ε γ A b:ℝ}(hA:0<A)(hb:0<b){x:ℝ}(hx:1/A< |x|):
    shortTimeFarEnvelope α s ε γ A x ^ b=
      (A^(b*(-α+ε))/(actualLogLevel 1 A)^(b*γ))*|x| ^((-1-(α-s-ε))*b):=by
  have hx0:0< |x|:=(one_div_pos.mpr hA).trans hx
  unfold shortTimeFarEnvelope
  rw [if_pos hx,Real.mul_rpow (div_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (actualLogLevel_pos 1 A).le _)) (by positivity),Real.div_rpow (by positivity) (Real.rpow_nonneg (actualLogLevel_pos 1 A).le _),
    ←Real.rpow_mul hA.le,←Real.rpow_mul (actualLogLevel_pos 1 A).le,←Real.rpow_mul (by positivity),
    Real.mul_rpow hA.le hx0.le]
  rw [show γ*b=b*γ by ring,div_mul_eq_mul_div,←mul_assoc,←Real.rpow_add hA]
  congr 2;ring

theorem shortTimeFarEnvelope_integral_exact {α s ε γ A b:ℝ}(hA:0<A)(hb:0<b)
    (hβ:1<b*(1+α-s-ε)):
    Integrable (fun x=>shortTimeFarEnvelope α s ε γ A x ^ b) ∧
      (∫x,shortTimeFarEnvelope α s ε γ A x ^ b)=
        (2/(b*(1+α-s-ε)-1))*A^(b*(1-s)-1)/(actualLogLevel 1 A)^(b*γ):=by
  let p:=(-1-(α-s-ε))*b
  let C:=A^(b*(-α+ε))/(actualLogLevel 1 A)^(b*γ)
  let P:ℝ→ℝ:=(Ioi (1/A)).indicator (fun x=>C*x^p)
  have hP0:p< -1:=by unfold p;nlinarith only [hβ]
  have hAInv:0<1/A:=one_div_pos.mpr hA
  have hPC:IntegrableOn (fun x:ℝ=>C*x^p) (Ioi (1/A)):= (integrableOn_Ioi_rpow_of_lt hP0 hAInv).const_mul C
  have hP:Integrable P:=hPC.integrable_indicator measurableSet_Ioi
  have H:∀x:ℝ,shortTimeFarEnvelope α s ε γ A x ^ b=P x+P (-x):=by
    intro x
    have H0 (y:ℝ)(hy:0≤y):shortTimeFarEnvelope α s ε γ A y ^ b=P y:=by
      by_cases h:1/A<y
      · rw [shortTimeFarEnvelope_power hA hb (by simpa [abs_of_nonneg hy] using h)]
        simp only [P,indicator_of_mem (show y∈Ioi (1/A) from h),abs_of_nonneg hy,C,p]
      · unfold shortTimeFarEnvelope P
        rw [abs_of_nonneg hy,if_neg h,Real.zero_rpow hb.ne',indicator_of_notMem (show y∉Ioi (1/A) from h)]
    rcases le_total 0 x with h|h
    · have hneg:(-x)∉Ioi (1/A):=fun H=>not_lt_of_ge (neg_nonpos.mpr h) (hAInv.trans H)
      rw [H0 x h,show P (-x)=0 by unfold P;rw [indicator_of_notMem hneg],add_zero]
    · have hneg:x∉Ioi (1/A):=fun H=>not_lt_of_ge h (hAInv.trans H)
      have He:shortTimeFarEnvelope α s ε γ A x=shortTimeFarEnvelope α s ε γ A (-x):=by simp [shortTimeFarEnvelope]
      rw [He,H0 (-x) (neg_nonneg.mpr h),show P x=0 by unfold P;rw [indicator_of_notMem hneg],zero_add]
  have hI:Integrable (fun x=>shortTimeFarEnvelope α s ε γ A x ^ b):=by
    have HH:=hP.add ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hP)
    exact HH.congr (ae_of_all _ (fun x=>(H x).symm))
  refine ⟨hI,?_⟩
  rw [integral_congr_ae (ae_of_all _ H)]
  change (∫x,P x+(P∘Neg.neg) x)=_
  rw [integral_add hP ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hP)]
  change (∫a,P a)+(∫a,P (-a))=_
  rw [(Measure.measurePreserving_neg (volume:Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
  unfold P
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_Ioi_rpow_of_lt hP0 hAInv]
  rw [one_div,Real.inv_rpow hA.le,←Real.rpow_neg hA.le]
  unfold C
  have Hpow:A^(b*(-α+ε))*A^(-(p+1))=A^(b*(1-s)-1):=by
    rw [←Real.rpow_add hA]
    congr 1
    unfold p
    ring
  rw [←Hpow]
  have hE:p+1= -(b*(1+α-s-ε)-1):=by unfold p;ring
  rw [hE,div_neg_eq_neg_div]
  ring

end
end R532
