module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace YauGap.Selection

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_fderiv_of_time_primitive {W G : ℝ → X → F} {v : X → F}
    (hv : Differentiable ℝ v) (hG : ∀ r, Differentiable ℝ (G r))
    (hc : Continuous (fun p : X × ℝ => G p.2 p.1))
    (hd : Continuous (fun p : X × ℝ => fderiv ℝ (G p.2) p.1))
    (hPrimitive : ∀ r ≥ 0, ∀ x, (∫ l in 0..r,G l x) = W r x - v x)
    {s : ℝ} (hs : 0 < s) (x : X) :
    HasDerivAt (fun r => fderiv ℝ (W r) x) (fderiv ℝ (G s) x) s := by
  have hD (r : ℝ) (hr : 0 ≤ r) :
      fderiv ℝ (W r) x = fderiv ℝ v x + ∫ l in 0..r, fderiv ℝ (G l) x := by
    have hh : HasFDerivAt (fun y => ∫ l in Ioc 0 r,G l y)
        (∫ l in Ioc 0 r,fderiv ℝ (G l) x) x :=
      hasFDerivAt_integral_of_continuousOn_fderiv
        (F := fun (y : X) (l : ℝ) => G l y) (x₀ := x) (s := Ioc 0 r) univ_mem isCompact_Icc
        measurableSet_Ioc (measure_Ioc_lt_top (μ := volume)).ne Ioc_subset_Icc_self hc.continuousOn
        (fun l _ => (hG l).differentiableOn) hd.continuousOn
    simp only [intervalIntegral.integral_of_le hr]
    have he : W r = fun y => (∫ l in Ioc 0 r,G l y)+v y := by
      funext y
      have ht := hPrimitive r hr y
      rw [intervalIntegral.integral_of_le hr] at ht
      rw [ht,sub_add_cancel]
    rw [he]
    exact (hh.fun_add (hv x).hasFDerivAt).fderiv.trans (add_comm _ _)
  have hBc : Continuous (fun r => fderiv ℝ (G r) x) := hd.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_hasDerivAt_right (hBc.intervalIntegrable 0 s)
    hBc.stronglyMeasurable.stronglyMeasurableAtFilter hBc.continuousAt
  apply (h.const_add (fderiv ℝ v x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact hD r (mem_Ioi.mp hr).le

end YauGap.Selection
