module
public import R532.Gliding.CubicRawSupport
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

def shortLogDensity (γ x:ℝ):ℝ:=x⁻¹*(Real.log x)^(-γ)

theorem shortLogDensity_tail {γ A:ℝ}(hγ:1<γ)(hA:1<A):
    IntegrableOn (shortLogDensity γ) (Ioi A) ∧
      ∫x in Ioi A,shortLogDensity γ x=(Real.log A)^(1-γ)/(γ-1):=by
  let F:=fun x:ℝ=> -(Real.log x)^(1-γ)/(γ-1)
  have hD:∀x∈Ici A,HasDerivAt F (shortLogDensity γ x) x:=by
    intro x hx
    have hx₁:1<x:=hA.trans_le hx
    have hx₀:0<x:=zero_lt_one.trans hx₁
    have hL:0<Real.log x:=Real.log_pos hx₁
    have H:=((Real.hasDerivAt_rpow_const (p:=1-γ) (Or.inl hL.ne')).comp x (Real.hasDerivAt_log hx₀.ne')).neg.div_const (γ-1)
    have H':HasDerivAt F (-((1-γ)*(Real.log x)^(1-γ-1)*x⁻¹)/(γ-1)) x:=H
    convert H' using 1
    unfold shortLogDensity
    rw [show 1-γ-1= -γ by ring]
    field_simp [show γ-1≠0 by linarith] <;> ring
  have hPos:∀x∈Ioi A,0≤shortLogDensity γ x:=by
    intro x hx
    unfold shortLogDensity
    positivity [show 0<x from (zero_lt_one.trans hA).trans hx,Real.log_pos (hA.trans hx)]
  have hLim:Tendsto F atTop (𝓝 0):=by
    unfold F
    have H: Tendsto (fun x:ℝ=>(Real.log x)^(1-γ)) atTop (𝓝 0):=by
      rw [show 1-γ= -(γ-1) by ring]
      change Tendsto ((fun y:ℝ=>y^(-(γ-1))) ∘ Real.log) atTop (𝓝 0)
      exact (tendsto_rpow_neg_atTop (show 0<γ-1 by linarith)).comp Real.tendsto_log_atTop
    simpa only [neg_zero,zero_div] using H.neg.div_const (γ-1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hPos hLim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hPos hLim]
  unfold F
  ring

theorem shortLogDensity_segment {γ A R:ℝ}(hγ:1<γ)(hA:1<A)(hR:A≤R):
    ∫x in A..R,shortLogDensity γ x=((Real.log A)^(1-γ)-(Real.log R)^(1-γ))/(γ-1):=by
  let F:=fun x:ℝ=> -(Real.log x)^(1-γ)/(γ-1)
  have hD:∀x∈uIcc A R,HasDerivAt F (shortLogDensity γ x) x:=by
    rw [uIcc_of_le hR]
    intro x hx
    have hx₁:1<x:=hA.trans_le hx.1
    have hx₀:0<x:=zero_lt_one.trans hx₁
    have hL:0<Real.log x:=Real.log_pos hx₁
    have H:=((Real.hasDerivAt_rpow_const (p:=1-γ) (Or.inl hL.ne')).comp x (Real.hasDerivAt_log hx₀.ne')).neg.div_const (γ-1)
    have H':HasDerivAt F (-((1-γ)*(Real.log x)^(1-γ-1)*x⁻¹)/(γ-1)) x:=H
    convert H' using 1
    unfold shortLogDensity
    rw [show 1-γ-1= -γ by ring]
    field_simp [show γ-1≠0 by linarith] <;> ring
  have hInt:IntervalIntegrable (shortLogDensity γ) volume A R:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact (shortLogDensity_tail hγ hA).1.mono_set Ioc_subset_Ioi_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt]
  unfold F
  ring

end
end R532
