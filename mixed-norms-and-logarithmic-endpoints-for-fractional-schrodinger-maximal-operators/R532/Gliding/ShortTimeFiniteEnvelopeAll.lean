module
public import R532.Gliding.ShortTimeNearAll

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual finite-b short-time kernel envelope in powered L^b. The near and far
regions are disjoint, and no pointwise kernel estimate is used at x=0. -/
theorem shortTime_finite_kernel_envelope_all {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∀A:ℝ,1≤A→∃E:ℝ→ℝ,Measurable E ∧ (∀x,0≤E x) ∧
      Integrable (fun x=>E x^b) ∧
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
  let C:=B+D
  have hC:0<C:=by unfold C;positivity
  intro A hA1
  have hA0:0<A:=zero_lt_one.trans_le hA1
  let N:=shortTimeNearEnvelope α s γ A
  let F:=shortTimeFarEnvelope α s ε γ A
  let E:=fun x=>C*(N x+F x)
  have hN:∀x,0≤N x:=shortTimeNearEnvelope_nonneg hA0
  have hF:∀x,0≤F x:=shortTimeFarEnvelope_nonneg hA0
  have hE:∀x,0≤E x:=fun x=>mul_nonneg hC.le (add_nonneg (hN x) (hF x))
  have hM:=shortTimeFiniteEnvelope_measurable α s ε γ A hA0.le
  have hNp:=shortTimeNearEnvelope_integrable_all hA1 hb0 hγ hκ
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
  refine ⟨E,measurable_const.mul (hM.1.add hM.2),hE,((hNp.add hFp).const_mul (C^b)).congr (ae_of_all _ (fun x=>(hEF x).symm)),?_⟩
  intro t ht x hx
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
