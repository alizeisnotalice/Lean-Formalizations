module
public import R532.Gliding.ShortTimeNearScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

def shortTimeNearEnvelope (α s γ A x:ℝ):ℝ:=
  if 0< |x| ∧ |x| ≤1/A then A^(-α*shortTimeTheta α s)*|x| ^(-actualKernelKappa α s)/(actualLogLevel 1 (1/ |x|))^γ else 0

theorem shortTimeNearEnvelope_nonneg {α s γ A:ℝ}(hA:0<A)(x:ℝ):0≤shortTimeNearEnvelope α s γ A x:=by
  unfold shortTimeNearEnvelope
  split
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _)
  · exact le_rfl

theorem shortTimeNearEnvelope_power {α s γ A b:ℝ}(hA:0<A)(hb:0<b)(hκ:actualKernelKappa α s=1/b)
    {x:ℝ}(hx:0< |x|)(hxA: |x| ≤1/A):
    shortTimeNearEnvelope α s γ A x ^ b=
      (A^(-α*shortTimeTheta α s*b))*shortSmallLogDensity (b*γ) |x|:=by
  unfold shortTimeNearEnvelope shortSmallLogDensity
  rw [if_pos ⟨hx,hxA⟩,Real.div_rpow (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _),Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_mul hA.le,←Real.rpow_mul hx.le,←Real.rpow_mul (actualLogLevel_pos 1 _).le,hκ,
    show -(1/b)*b= -1 by field_simp,Real.rpow_neg_one,div_eq_mul_inv,←Real.rpow_neg (actualLogLevel_pos 1 _).le]
  rw [show -(γ*b)=-(b*γ) by ring]
  ring

theorem shortTimeNearEnvelope_integral {α s γ b:ℝ}(hb:0<b)(hβ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∃C>0,∀ᶠ A:ℝ in atTop,
      ∫x,shortTimeNearEnvelope α s γ A x^b≤
        C*A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ):=by
  obtain ⟨c,hc,C,hC,hRate⟩:=shortSmallLogDensity_rate (β:=b*γ) (k:=1) hβ (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hRate] with A hA hRate
  have hAInv:A^(-(1:ℝ))=1/A:=by rw [Real.rpow_neg_one,one_div]
  let E:=fun x=>shortTimeNearEnvelope α s γ A x^b
  have hE:∀x:ℝ,E x=E |x|:=by
    intro x
    unfold E shortTimeNearEnvelope
    simp only [abs_abs]
  have hEq:(∫x,E x)=2*(∫x in Ioi (0:ℝ),E x):=by
    calc
      _=∫x,E |x|:=integral_congr_ae (ae_of_all _ hE)
      _=_:=integral_comp_abs
  have hE' :∀x∈Ioi (0:ℝ), E x=(Ioc (0:ℝ) (1/A)).indicator (fun x=>A^(-α*shortTimeTheta α s*b)*shortSmallLogDensity (b*γ) x) x:=by
    intro x hx
    have hx₀:0<x:=hx
    by_cases h:x≤1/A
    · rw [indicator_of_mem (show x∈Ioc (0:ℝ) (1/A) from ⟨hx,h⟩)]
      have H:=shortTimeNearEnvelope_power (s:=s) (γ:=γ) (α:=α) hA hb hκ (x:=x) (by rw [abs_of_pos hx₀];exact hx₀) (by rw [abs_of_pos hx₀];exact h)
      unfold E
      rwa [abs_of_pos hx₀] at H
    · rw [indicator_of_notMem (show x∉Ioc (0:ℝ) (1/A) from fun hx=>h hx.2)]
      unfold E shortTimeNearEnvelope
      rw [abs_of_pos hx₀,if_neg (fun H=>h H.2),Real.zero_rpow hb.ne']
  have hI:(∫x in Ioi (0:ℝ),E x)=A^(-α*shortTimeTheta α s*b)*(∫x in Ioc (0:ℝ) (1/A),shortSmallLogDensity (b*γ) x):=by
    rw [setIntegral_congr_fun measurableSet_Ioi hE',integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr Ioc_subset_Ioi_self,integral_const_mul]
  change (∫x,E x)≤_
  rw [hEq,hI]
  rw [hAInv] at hRate
  calc
    _≤2*(A^(-α*shortTimeTheta α s*b)*(C*(actualLogLevel 1 A)^(1-b*γ))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRate.2 (by positivity)) (by norm_num)
    _=_:=by ring

end
end R532
