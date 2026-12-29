module
public import R532.Gliding.ShortTimeNearKernel
public import R532.Gliding.ShortTimeFiniteLogCompare

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

def shortTimeTheta (α s:ℝ):ℝ:=max (1/2-s) 0/(1-α)

theorem shortTimeTheta_nonneg {α:ℝ}(hα:α<1)(s:ℝ):0≤shortTimeTheta α s:=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr hα.le)

theorem shortTimeKernelKappa {α s:ℝ}(hα:0<α)(hα₁:α<1):
    actualKernelKappa α s=1-s+α*shortTimeTheta α s:=by
  rw [actualKernelKappa_eq hα hα₁]
  unfold shortTimeTheta
  ring

theorem shortTime_near_diff_kernel {α s:ℝ}(hα:0<α)(hα₁:α<1)(hs:0<s)(hs₁:s<1)(γ:ℝ):
    ∃C>0,∀A≥1,∀t:ℝ, |t| ≤A^(-α)→∀x:ℝ,0< |x|→ |x| ≤1/A→
      ‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤
      C*A^(-α*shortTimeTheta α s)*|x| ^(-actualKernelKappa α s)/(actualLogLevel 1 (1/ |x|))^γ:=by
  obtain ⟨C,hC,hK⟩:=shortKernel_near_time hα hα₁ hs hs₁ γ
  refine ⟨2*C,by positivity,?_⟩
  intro A hA t ht x hx hxA
  let r:=|x|
  let θ:=shortTimeTheta α s
  let N:=1/r
  have hA₀:0<A:=zero_lt_one.trans_le hA
  have hN:0<N:=one_div_pos.mpr hx
  have hθ:0≤θ:=shortTimeTheta_nonneg hα₁ _
  have hNA:A≤N:=by
    have H:=one_div_le_one_div_of_le hx hxA
    simpa only [N,r,one_div,inv_inv] using H
  have hR:r≤1:=hxA.trans ((div_le_one hA₀).mpr hA)
  have hT:A^(-α)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  have hB:∀u:ℝ, |u| ≤A^(-α)→
      max 1 ((|u| *N^α)^θ)≤(N/A)^(α*θ):=by
    intro u hu
    have hNA₁:1≤N/A:=(one_le_div hA₀).mpr hNA
    apply max_le (Real.one_le_rpow hNA₁ (by positivity))
    have H: |u| *N^α≤(N/A)^α:=by
      rw [Real.div_rpow hN.le hA₀.le,Real.rpow_neg hA₀.le] at *
      exact (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hN.le _)).trans_eq (by ring)
    exact (Real.rpow_le_rpow (by positivity) H hθ).trans_eq (by rw [←Real.rpow_mul (by positivity)])
  have hW:0<actualLogLevel 1 N^γ:=Real.rpow_pos_of_pos (actualLogLevel_pos 1 N) _
  have hRpow:0≤r^(s-1):=Real.rpow_nonneg hx.le _
  have hK':∀u:ℝ, |u| ≤A^(-α)→
      ‖actualFractionalKernel α s γ 0 0 u x‖≤ C*A^(-α*θ)*r^(-actualKernelKappa α s)/(actualLogLevel 1 N)^γ:=by
    intro u hu
    have H:=hK u (hu.trans hT) x hx hR
    change ‖actualFractionalKernel α s γ 0 0 u x‖≤C*r^(s-1)/actualLogWeight γ 0 0 N*
      max 1 ((|u| *N^α)^θ) at H
    unfold actualLogWeight at H
    rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one] at H
    refine H.trans ((mul_le_mul_of_nonneg_left (hB u hu) (by positivity)).trans_eq ?_)
    have H':(N/A)^(α*θ)=r^(-α*θ)*A^(-α*θ):=by
      unfold N
      rw [Real.div_rpow (by positivity) hA₀.le,one_div,Real.inv_rpow (show 0≤r from hx.le),div_eq_mul_inv,←Real.rpow_neg (show 0≤r from hx.le),←Real.rpow_neg hA₀.le]
      congr 1 <;> ring
    rw [H',shortTimeKernelKappa hα hα₁]
    change C*r^(s-1)/(actualLogLevel 1 N)^γ*(r^(-α*θ)*A^(-α*θ))=
      C*A^(-α*θ)*r^(-(1-s+α*θ))/(actualLogLevel 1 N)^γ
    rw [show s-1=-(1-s) by ring,show -(1-s+α*θ)=-(1-s)+(-α*θ) by ring,Real.rpow_add hx]
    ring
  have hZero: |(0:ℝ)| ≤A^(-α):=by rw [abs_zero];positivity
  exact (norm_sub_le _ _).trans ((add_le_add (hK' t ht) (hK' 0 hZero)).trans_eq (by ring))

end
end R532
