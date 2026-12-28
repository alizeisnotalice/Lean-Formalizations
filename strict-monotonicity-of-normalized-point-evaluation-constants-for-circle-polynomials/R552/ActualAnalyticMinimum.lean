module
public import R552.ActualToothQBoundary
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial Bornology
open scoped ENNReal BigOperators ComplexConjugate

/-- A bounded-domain minimum principle with only actual one-sided boundary
lower limits. It avoids requiring the imaginary part of the analytic function
to extend as boundary data. -/
theorem real_analytic_minimum_liminf {U : Set ℂ} (ho : IsOpen U) (hb : IsBounded U) {F : ℂ→ℂ}
    (hF : AnalyticOnNhd ℂ F U)
    (hbd : ∀ v∈closure U, v∉U → ∀ ε>0, ∀ᶠ w in 𝓝[U] v,-ε≤(F w).re)
    {z : ℂ} (hz : z∈U) : 0≤(F z).re := by
  by_contra! hneg
  let c := (F z).re/2
  have hc : c<0 := by dsimp [c]; linarith
  let V := U∩{w | (F w).re<c}
  have hV : V⊆U := inter_subset_left
  have hzV : z∈V := ⟨hz,by change (F z).re<c; dsimp [c]; linarith⟩
  have hVopen : IsOpen V := by
    exact (((Complex.continuous_re.comp_continuousOn hF.continuousOn).isOpen_inter_preimage ho isOpen_Iio) :
      IsOpen (U∩(fun w => (F w).re) ⁻¹' Iio c))
  have hclosure : closure V⊆U := by
    intro v hv
    by_contra hvU
    have h1 := hbd v (closure_mono hV hv) hvU (-c/2) (by linarith)
    have h2 : ∀ᶠ w in 𝓝[V] v,-(-c/2)≤(F w).re := h1.filter_mono (nhdsWithin_mono _ hV)
    haveI : NeBot (𝓝[V] v) := mem_closure_iff_nhdsWithin_neBot.mp hv
    obtain ⟨w,hw,hw'⟩ := (h2.and self_mem_nhdsWithin).exists
    have hh : (F w).re<c := hw'.2
    linarith
  let G (w : ℂ) := Complex.exp (-F w)
  have hG : AnalyticOnNhd ℂ G U := fun w hw => analyticAt_cexp.comp (hF w hw).neg
  have hd : DiffContOnCl ℂ G V :=
    ⟨(hG.mono hV).differentiableOn,(hG.mono hclosure).continuousOn⟩
  have hFront (v : ℂ) (hv : v∈frontier V) : ‖G v‖≤Real.exp (-c) := by
    have hv' : v∈closure V := frontier_subset_closure hv
    have hvU := hclosure hv'
    have hnot : v∉V := by
      intro h
      exact (show v∉interior V from hv.2) (hVopen.interior_eq.symm ▸ h)
    have hvc : c≤(F v).re := by
      by_contra! h
      exact hnot ⟨hvU,h⟩
    unfold G
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le (hb.subset hV) hd hFront (subset_closure hzV)
  change ‖Complex.exp (-F z)‖≤Real.exp (-c) at H
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp] at H
  dsimp [c] at H
  linarith
end R552
