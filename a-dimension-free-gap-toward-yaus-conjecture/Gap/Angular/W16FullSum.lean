module

public import Gap.Angular.MovingDualAverage

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- Exhaustion by finite positive dual contributions passes to the original
full pairing under the exact Pareto density. No uniform finiteness of the
pointwise partition in logarithmic time is needed. -/
theorem full_positive_mellin_sum_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (f : ℤ → ℝ → X → ℝ) (g : ℝ → X → ℝ)
    (hf : ∀ j, Measurable (Function.uncurry (f j))) (hg : Measurable (Function.uncurry g))
    (hf₀ : ∀ j z x, 0 ≤ f j z x) (hg₀ : ∀ z x, 0 ≤ g z x)
    (hFull : ∀ z > 1, ∀ᵐ x ∂ν, ∃ B : Finset ℤ, g z x ≤ ∑ j ∈ B,f j z x)
    (K : ℝ) (hK : 0 ≤ K)
    (hFinite : ∀ B : Finset ℤ, (∀ z > 1, Integrable (fun x ↦ ∑ j ∈ B,f j z x) ν) ∧
      IntegrableOn (fun z ↦ (96/z^97)*(∫ x,∑ j ∈ B,f j z x ∂ν)) (Ioi 1) ∧
      (∫ z in Ioi 1,(96/z^97)*(∫ x,∑ j ∈ B,f j z x ∂ν)) ≤ K) :
    Integrable (fun z : ℝ × X ↦ (96/z.1^97)*g z.1 z.2) ((volume.restrict (Ioi (1:ℝ))).prod ν) ∧
    IntegrableOn (fun z ↦ (96/z^97)*(∫ x,g z x ∂ν)) (Ioi 1) ∧
      (∫ z in Ioi 1,(96/z^97)*(∫ x,g z x ∂ν)) ≤ K := by
  let μ := volume.restrict (Ioi (1:ℝ))
  let w (z : ℝ) := 96/z^97
  let F (j : ℤ) (z : ℝ × X) := w z.1*f j z.1 z.2
  let G (z : ℝ × X) := w z.1*g z.1 z.2
  have hw : Measurable w := measurable_const.div (measurable_id.pow_const 97)
  have hw₀ (z : ℝ) (hz : 1 < z) : 0 ≤ w z := by unfold w; have := zero_lt_one.trans hz; positivity
  have hFm (j : ℤ) : Measurable (F j) := (hw.comp measurable_fst).mul (hf j)
  have hGm : Measurable G := (hw.comp measurable_fst).mul hg
  have hμ : ∀ᵐ z ∂μ, 1 < z := ae_restrict_mem measurableSet_Ioi
  have hζ : ∀ᵐ z ∂μ.prod ν, 1 < z.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
      (hμ.mono fun _ hx ↦ ae_of_all _ fun _ ↦ hx)
  have hFI (B : Finset ℤ) : Integrable (fun z ↦ ∑ j ∈ B,F j z) (μ.prod ν) := by
    refine (integrable_prod_iff ((Finset.measurable_sum B fun j _ ↦ hFm j).aestronglyMeasurable)).2 ⟨?_,?_⟩
    · filter_upwards [hμ] with z hz
      simpa only [F,Finset.mul_sum] using ((hFinite B).1 z hz).const_mul (w z)
    · apply (hFinite B).2.1.congr
      filter_upwards [hμ] with z hz
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change w z*(∑ j ∈ B,f j z x) = ‖∑ j ∈ B,w z*f j z x‖
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₀ z hz) (hf₀ j z x)),Finset.mul_sum]
  have hFD (B : Finset ℤ) : ∫⁻ z,∑ j ∈ B,ENNReal.ofReal (F j z) ∂μ.prod ν ≤ ENNReal.ofReal K := by
    have hI := hFI B
    have hAE : ∀ᵐ z ∂μ.prod ν, 0 ≤ ∑ j ∈ B,F j z := hζ.mono fun z hz ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₀ z.1 hz) (hf₀ j z.1 z.2)
    calc
      _ = ∫⁻ z,ENNReal.ofReal (∑ j ∈ B,F j z) ∂μ.prod ν := by
        apply lintegral_congr_ae
        filter_upwards [hζ] with z hz
        exact (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hw₀ z.1 hz) (hf₀ j z.1 z.2))).symm
      _ = ENNReal.ofReal (∫ z,∑ j ∈ B,F j z ∂μ.prod ν) := (ofReal_integral_eq_lintegral_ofReal hI hAE).symm
      _ = ENNReal.ofReal (∫ z,w z*(∫ x,∑ j ∈ B,f j z x ∂ν) ∂μ) := by
        rw [integral_prod _ hI]
        congr 1
        simp_rw [F,← Finset.mul_sum,integral_const_mul]
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (hFinite B).2.2
  have hFsum : ∫⁻ z,∑' j,ENNReal.ofReal (F j z) ∂μ.prod ν ≤ ENNReal.ofReal K := by
    rw [lintegral_tsum fun j ↦ (hFm j).ennreal_ofReal.aemeasurable,ENNReal.tsum_eq_iSup_sum]
    apply iSup_le fun B ↦ ?_
    rw [← lintegral_finsetSum B fun j _ ↦ (hFm j).ennreal_ofReal]
    exact hFD B
  have hGa : ∀ᵐ z ∂μ.prod ν, ENNReal.ofReal (G z) ≤ ∑' j,ENNReal.ofReal (F j z) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hGm.ennreal_ofReal (Measurable.tsum fun j ↦ (hFm j).ennreal_ofReal))).2
    filter_upwards [hμ] with z hz
    filter_upwards [hFull z hz] with x hx
    obtain ⟨B,hb⟩ := hx
    have h₁ := mul_le_mul_of_nonneg_left hb (hw₀ z hz)
    rw [Finset.mul_sum] at h₁
    exact (ENNReal.ofReal_le_ofReal h₁).trans
      ((ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hw₀ z hz) (hf₀ j z x))).le.trans
        (ENNReal.sum_le_tsum B))
  have hGfi : ∫⁻ z,ENNReal.ofReal (G z) ∂μ.prod ν ≤ ENNReal.ofReal K := (lintegral_mono_ae hGa).trans hFsum
  have hG₀ : ∀ᵐ z ∂μ.prod ν, 0 ≤ G z := hζ.mono fun z hz ↦ mul_nonneg (hw₀ z.1 hz) (hg₀ z.1 z.2)
  have hGi : Integrable G (μ.prod ν) := by
    refine ⟨hGm.aestronglyMeasurable,?_⟩
    change ∫⁻ z,‖G z‖ₑ ∂μ.prod ν < ⊤
    have he : (fun z ↦ ‖G z‖ₑ) =ᵐ[μ.prod ν] fun z ↦ ENNReal.ofReal (G z) := hG₀.mono fun z hz ↦ by
      change ‖G z‖ₑ = ENNReal.ofReal (G z)
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hz]
    rw [lintegral_congr_ae he]
    exact hGfi.trans_lt ENNReal.ofReal_lt_top
  have hGInt : (∫ z,G z ∂μ.prod ν) ≤ K := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGi hG₀] at hGfi
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp hGfi
  refine ⟨hGi,?_,?_⟩
  · apply ((integrable_prod_iff hGi.aestronglyMeasurable).1 hGi).2.congr
    filter_upwards [hμ] with z hz
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (mul_nonneg (hw₀ z hz) (hg₀ z x)))
  · rw [integral_prod G hGi] at hGInt
    simpa only [G,integral_const_mul] using hGInt

end YauGap.Geometry
