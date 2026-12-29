module
public import R532.Gliding.ShortTimeNearIntegrable

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortTimeTheta_le_half {α s b:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    (hκ:actualKernelKappa α s=1/b):shortTimeTheta α s≤1/2:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  have H:1/b≤1:=(div_le_one hb0).mpr hb
  rw [←hκ,shortTimeKernelKappa hα hα1] at H
  by_cases hs:s≥1/2
  · unfold shortTimeTheta
    rw [max_eq_right (by linarith:1/2-s≤0),zero_div]
    norm_num
  · have hθ:shortTimeTheta α s*(1-α)=1/2-s:=by
      unfold shortTimeTheta
      rw [max_eq_left (by linarith:0≤1/2-s),div_mul_cancel₀ _ (sub_ne_zero.mpr hα1.ne')]
    nlinarith only [H,hθ]

theorem shortNonneg_rpow_measurable {f:ℝ→ℝ}(hf:Measurable f)(hF:∀x,0≤f x)(p:ℝ):
    Measurable (fun x=>f x^p):=by
  let g:=fun x:ℝ=>if f x=0 then (0:ℝ)^p else Real.exp (Real.log (f x)*p)
  have hg:Measurable g:=measurable_const.ite (measurableSet_eq_fun hf measurable_const)
    (Real.continuous_exp.measurable.comp ((Real.measurable_log.comp hf).mul_const p))
  have he:(fun x=>f x^p)=g:=by
    funext x
    by_cases h:f x=0
    · simp [g,h]
    · rw [show g x=Real.exp (Real.log (f x)*p) by simp [g,h],Real.rpow_def_of_pos (lt_of_le_of_ne (hF x) (Ne.symm h))]
  rw [he];exact hg

theorem shortTimeFiniteEnvelope_measurable (α s ε γ A:ℝ)(hA:0≤A):
    Measurable (shortTimeNearEnvelope α s γ A) ∧ Measurable (shortTimeFarEnvelope α s ε γ A):=by
  have hAbs:Measurable (fun x:ℝ=>|x|):=continuous_abs.measurable
  have hLog:Measurable (fun x:ℝ=>actualLogLevel 1 (1/ |x|)):=
    (actualLogLevel_smooth 1).continuous.measurable.comp (measurable_const.div hAbs)
  have hn:Measurable (fun x:ℝ=>A^(-α*shortTimeTheta α s)*|x| ^(-actualKernelKappa α s)/(actualLogLevel 1 (1/ |x|))^γ):=
    (measurable_const.mul (shortNonneg_rpow_measurable hAbs (fun x=>abs_nonneg x) _)).div (shortNonneg_rpow_measurable hLog (fun x=>(actualLogLevel_pos 1 _).le) _)
  have hf:Measurable (fun x:ℝ=>A^(1-s)/(actualLogLevel 1 A)^γ*(A*|x|) ^(-1-(α-s-ε))):=
    measurable_const.mul (shortNonneg_rpow_measurable (show Measurable (fun x:ℝ=>A*|x|) from measurable_const.mul hAbs) (fun x=>mul_nonneg hA (abs_nonneg x)) _)
  constructor
  · unfold shortTimeNearEnvelope
    exact hn.ite ((measurableSet_lt measurable_const hAbs).inter (measurableSet_le hAbs measurable_const)) measurable_const
  · unfold shortTimeFarEnvelope
    exact hf.ite (measurableSet_lt measurable_const hAbs) measurable_const

/-- Actual finite-b short-time kernel envelope in powered L^b. The near and far
regions are disjoint, and no pointwise kernel estimate is used at x=0. -/
theorem shortTime_finite_kernel_envelope {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∃C>0,∀ᶠ A:ℝ in atTop,∃E:ℝ→ℝ,Measurable E ∧ (∀x,0≤E x) ∧
      Integrable (fun x=>E x^b) ∧
      (∫x,E x^b)≤C*A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ) ∧
      ∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤E x:=by
  let ε:=α/4
  have hε:0<ε:=by unfold ε;positivity
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hθ:=shortTimeTheta_le_half hα hα1 hb hκ
  have hκ':1/b=1-s+α*shortTimeTheta α s:=hκ.symm.trans (shortTimeKernelKappa hα hα1)
  have hβ: -1<α-s-ε:=by unfold ε;linarith
  have hβ1:α-s-ε<1:=by unfold ε;linarith
  have hpow:1<b*(1+α-s-ε):=by
    rw [mul_comm b]
    apply (div_lt_iff₀ hb0).mp
    rw [hκ']
    unfold ε
    nlinarith only [mul_le_mul_of_nonneg_left hθ hα.le,hα]
  have hExp:b*(1-s)-1= -α*shortTimeTheta α s*b:=by
    have H:1=(1-s+α*shortTimeTheta α s)*b:= (div_eq_iff hb0.ne').mp hκ'
    linear_combination -H
  obtain ⟨B,hB,hNear⟩:=shortTime_near_diff_kernel hα hα1 hs hs1 γ
  obtain ⟨D,hD,hFar⟩:=shortTime_far_diff_kernel hα hα1 hs hε hβ hβ1 γ
  obtain ⟨K,hK,hNearInt⟩:=shortTimeNearEnvelope_integral hb0 hγ hκ
  let C:=B+D
  have hC:0<C:=by unfold C;positivity
  let J:=2/(b*(1+α-s-ε)-1)
  have hJ:0<J:=div_pos (by norm_num) (sub_pos.mpr hpow)
  refine ⟨C^b*(K+J),by positivity,?_⟩
  filter_upwards [hNearInt,eventually_ge_atTop (Real.exp 1)] with A hI hA
  have hA0:0<A:=(Real.exp_pos 1).trans_le hA
  have hA1:1≤A:=(Real.one_le_exp (by norm_num)).trans hA
  let N:=shortTimeNearEnvelope α s γ A
  let F:=shortTimeFarEnvelope α s ε γ A
  let E:=fun x=>C*(N x+F x)
  have hN:∀x,0≤N x:=shortTimeNearEnvelope_nonneg hA0
  have hF:∀x,0≤F x:=shortTimeFarEnvelope_nonneg hA0
  have hE:∀x,0≤E x:=fun x=>mul_nonneg hC.le (add_nonneg (hN x) (hF x))
  have hM:=shortTimeFiniteEnvelope_measurable α s ε γ A hA0.le
  have hNp:=shortTimeNearEnvelope_integrable hA hb0 hγ hκ
  obtain ⟨hFp,hFI⟩:=shortTimeFarEnvelope_integral_exact (α:=α) (s:=s) (ε:=ε) (γ:=γ) hA0 hb0 hpow
  have hEF:∀x:ℝ,E x^b=C^b*(N x^b+F x^b):=by
    intro x
    unfold E
    rw [Real.mul_rpow hC.le (add_nonneg (hN x) (hF x))]
    by_cases H:|x| ≤1/A
    · have H':F x=0:=by unfold F shortTimeFarEnvelope;rw [if_neg (not_lt_of_ge H)]
      rw [H',add_zero,Real.zero_rpow hb0.ne',add_zero]
    · have H':N x=0:=by unfold N shortTimeNearEnvelope;rw [if_neg (fun H'=>H H'.2)]
      rw [H',zero_add,Real.zero_rpow hb0.ne',zero_add]
  refine ⟨E,measurable_const.mul (hM.1.add hM.2),hE,((hNp.add hFp).const_mul (C^b)).congr (ae_of_all _ (fun x=>(hEF x).symm)),?_,?_⟩
  · rw [integral_congr_ae (ae_of_all _ hEF),integral_const_mul,integral_add hNp hFp,hFI,hExp]
    have hLog:1≤actualLogLevel 1 A:=actualLogLevel_ge_one 1 A
    have hLogP:1≤actualLogLevel 1 A:=hLog
    have hL:(actualLogLevel 1 A)^(-(b*γ))≤(actualLogLevel 1 A)^(1-b*γ):=
      Real.rpow_le_rpow_of_exponent_le hLogP (by linarith)
    have hFarI:J*A^(-α*shortTimeTheta α s*b)/(actualLogLevel 1 A)^(b*γ)≤
        J*(A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ)):=by
      rw [div_eq_mul_inv,←Real.rpow_neg (zero_le_one.trans hLogP),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hA0.le _)) hJ.le
    calc
      _≤ C^b*(K*A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ)+J*(A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ))):=mul_le_mul_of_nonneg_left (add_le_add hI hFarI) (Real.rpow_nonneg hC.le _)
      _=_:=by ring
  · intro t ht x hx
    have hx0:0< |x|:=abs_pos.mpr hx
    by_cases H:|x| ≤1/A
    · have HH:=hNear A hA1 t ht x hx0 H
      have HN:N x=A^(-α*shortTimeTheta α s)*|x| ^(-actualKernelKappa α s)/(actualLogLevel 1 (1/ |x|))^γ:=by unfold N shortTimeNearEnvelope;rw [if_pos ⟨hx0,H⟩]
      rw [mul_assoc,mul_div_assoc,←HN] at HH
      exact HH.trans (by unfold E C;nlinarith only [mul_nonneg hD.le (hN x),mul_nonneg hC.le (hF x)])
    · have HH:=hFar A hA1 t ht x (le_of_not_ge H)
      have HF:F x=A^(1-s)/(actualLogLevel 1 A)^γ*(A*|x|) ^(-1-(α-s-ε)):=by unfold F shortTimeFarEnvelope;rw [if_pos (lt_of_not_ge H)]
      rw [show D*A^(1-s)/(actualLogLevel 1 A)^γ*(A*|x|) ^(-1-(α-s-ε))=D*F x by rw [HF];ring] at HH
      exact HH.trans (by unfold E C;nlinarith only [mul_nonneg hB.le (hF x),mul_nonneg hC.le (hN x)])

end
end R532
