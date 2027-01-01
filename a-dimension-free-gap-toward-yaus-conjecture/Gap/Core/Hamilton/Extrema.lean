module
public import Gap.Core.Heat.Comparison
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # One-sided and second-order minimum tests on a closed interval -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat.Hamilton

variable {f g : ℝ → ℝ} {d u v x : ℝ}

theorem decrease_right (hv : x < v) (hd : HasDerivAt f d x) (hp : d < 0) :
    ∃ y ∈ Ioo x v, f y < f x := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds hp)
  have hv' : ∀ᶠ y in 𝓝[>] x, y < v := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)
  obtain ⟨y,hy,h1,h2⟩ := (h.and (hv'.and eventually_mem_nhdsWithin)).exists
  have hy' : x < y := h2
  rw [slope_def_field] at hy
  refine ⟨y, ⟨hy',h1⟩, ?_⟩
  exact lt_of_not_ge fun hge => hy.not_ge (div_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hy'.le))

theorem interior_zero (hx : x ∈ Ioo u v) (hm : IsMinOn f (Icc u v) x)
    (hd : HasDerivAt f d x) : d = 0 :=
  (hm.isLocalMin (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero hd

theorem interior_second_nonneg (hx : x ∈ Ioo u v) (hm : IsMinOn f (Icc u v) x)
    (hg : ∀ z ∈ Icc u v, HasDerivAt f (g z) z) (hd : HasDerivAt g d x) : 0 ≤ d := by
  have he := interior_zero hx hm (hg x (Ioo_subset_Icc_self hx))
  by_contra! hdneg
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds hdneg)
  obtain ⟨z,hz,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨y,hxy,hy⟩ := exists_between (lt_min (mem_Ioi.mp hz) hx.2)
  have hyz := (lt_min_iff.mp hy).1
  have hyv := (lt_min_iff.mp hy).2
  have hsub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1.le hyv.le
  obtain ⟨c,hc,hder⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun w hw => (hg w (hsub hw)).continuousAt.continuousWithinAt)
    (fun w hw => hg w (hsub (Ioo_subset_Icc_self hw)))
  have hneg : slope g x c < 0 := hs ⟨hc.1,hc.2.trans hyz⟩
  rw [slope_def_field,he,sub_zero,hder] at hneg
  exact hneg.not_ge (div_nonneg
    (div_nonneg (sub_nonneg.mpr (hm (hsub (right_mem_Icc.mpr hxy.le)))) (sub_nonneg.mpr hxy.le))
    (sub_nonneg.mpr hc.1.le))

end YauGap.Heat.Hamilton
