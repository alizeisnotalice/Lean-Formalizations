module
public import R552.ActualSmallMiddleChannel
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallMiddleChannel_horizontal {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {η : ℝ} (hη : 0<η) :
    Real.pi-smallMiddleθ n p≤(actualComparisonChannel n (by omega) p (actual_middle_node n).val η).re ∧
    (actualComparisonChannel n (by omega) p (actual_middle_node n).val η).re≤
      Real.pi-smallForwardSlope n p*((n+1:ℝ)/2-smallMiddleX n) := by
  let hN : 0<n := by omega
  let j := smallMiddleX n
  let a := (n+1:ℝ)/2
  let lam := smallForwardSlope n p
  let B := smallMiddleB n p
  let f (x : ℝ) := (smallForwardFullF n hN p ((x:ℂ)+(η:ℂ)*Complex.I)).re
  have hJ := smallMiddleX_bounds hn
  have h0 : 0<j := (show 0<(n+1:ℝ)/4 by positivity).trans_le hJ.1
  have hja : j≤a := hJ.2.1
  have hs (x : ℝ) (hx : x∈Icc j a) : (x:ℂ)+(η:ℂ)*Complex.I∈smallForwardStrip n := by
    simp only [smallForwardStrip,mem_setOf_eq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨h0.trans_le hx.1,hx.2.trans_lt (by unfold a; linarith [show 0≤(n:ℝ) by positivity])⟩
  let g (x : ℝ) := lam*(1+(deriv (smallForwardFullH n hN p) ((x:ℂ)+(η:ℂ)*Complex.I)).re)
  have hD (x : ℝ) (hx : x∈Icc j a) : HasDerivAt f (g x) x := by
    have H := (smallForwardFullF_derivative hN p hp (hs x hx)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt x
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.add_const ((η:ℂ)*Complex.I))
    have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H
    simpa [f,g,lam,ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
      Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.ofReal_one,one_mul,mul_one,Complex.mul_re,Complex.add_re,Function.comp_def] using H'
  have hB (x : ℝ) (hx : x∈Icc j a) : lam≤g x ∧ g x≤lam*(1+B) := by
    have H := smallMiddleH_deriv_bound hn p hp (w:=(x:ℂ)+(η:ℂ)*Complex.I) (by simpa [Complex.add_re,Complex.mul_re] using hx)
    have hlam := smallForwardSlope_pos n p
    have H' := (Complex.re_le_norm (deriv (smallForwardFullH n hN p) ((x:ℂ)+(η:ℂ)*Complex.I))).trans H.2
    unfold g
    exact ⟨by nlinarith [mul_nonneg hlam.le H.1],mul_le_mul_of_nonneg_left (add_le_add_right H' 1) hlam.le⟩
  have hm : MonotoneOn (fun x=>f x-lam*x) (Icc j a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact ((hD x hx).sub ((hasDerivAt_id x).const_mul lam)).continuousAt.continuousWithinAt
    · intro x hx; exact ((hD x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul lam)).differentiableAt.differentiableWithinAt
    · intro x hx; have H := ((hD x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul lam))
      have Hf : (f - fun y=>lam*id y) = (fun x=>f x-lam*x) := by funext y; rfl
      rw [Hf,mul_one] at H
      rw [H.deriv]
      exact sub_nonneg.mpr (hB x (interior_subset hx)).1
  have hM : MonotoneOn (fun x=>lam*(1+B)*x-f x) (Icc j a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact (((hasDerivAt_id x).const_mul (lam*(1+B))).sub (hD x hx)).continuousAt.continuousWithinAt
    · intro x hx; exact (((hasDerivAt_id x).const_mul (lam*(1+B))).sub (hD x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx; have H := (((hasDerivAt_id x).const_mul (lam*(1+B))).sub (hD x (interior_subset hx)))
      have Hf : ((fun y=>lam*(1+B)*id y) - f) = (fun x=>lam*(1+B)*x-f x) := by funext y; rfl
      rw [Hf,mul_one] at H
      rw [H.deriv]
      exact sub_nonneg.mpr (hB x (interior_subset hx)).2
  have hl := hm ⟨le_rfl,hja⟩ ⟨hja,le_rfl⟩ hja
  have hu := hM ⟨le_rfl,hja⟩ ⟨hja,le_rfl⟩ hja
  have hfa : f a=Real.pi := by
    unfold f
    rw [smallForwardFullF_upper_eq hN p (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,hη])]
    exact smallForwardF_midline hN p hp (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,hη]) (by simp [a,Complex.add_re,Complex.mul_re])
  have hfj : f j=(actualComparisonChannel n hN p (actual_middle_node n).val η).re := by
    unfold f j
    rw [smallForwardFullF_upper_eq hN p (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,hη])]
    exact congrArg Complex.re (smallForwardF_channel_eq hN p (actual_middle_node n).val η)
  change f j-lam*j≤f a-lam*a at hl
  change lam*(1+B)*j-f j≤lam*(1+B)*a-f a at hu
  rw [hfa,hfj] at hl hu
  change Real.pi-lam*(a-j)*(1+B)≤_ ∧ _≤Real.pi-lam*(a-j)
  exact ⟨by nlinarith,by linarith⟩

end R552
