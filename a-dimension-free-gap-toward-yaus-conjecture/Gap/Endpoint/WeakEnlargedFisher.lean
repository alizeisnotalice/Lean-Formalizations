module

public import Gap.Recovery.ActualPositiveWeakClosed
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

private theorem fisher_two_squares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪A x,x⟫_ℝ) (f g : ℝ) (df dg : E) :
    ⟪A ((2*f) • df+(2*g) • dg),(2*f) • df+(2*g) • dg⟫_ℝ/(f^2+g^2) ≤
      4*(⟪A df,df⟫_ℝ+⟪A dg,dg⟫_ℝ) := by
  by_cases h : f^2+g^2 = 0
  · rw [h,div_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (hA _) (hA _))
  apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h))).2
  have hX := hA (g • df-f • dg)
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at hX ⊢
  nlinarith only [hX]

/-- Weak Fisher budget for (V=ψ+F^2) when the enlarged cutoff is the
square of a first-jet profile. The Fisher bound uses the actual
intrinsic first jets and permits zeros of both components. -/
theorem weak_enlarged_marker_fisher {ρ u f : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    {du df : Amb n → Amb n} (hu : VolumeHOne u du) (hf : VolumeHOne f df)
    (huB : ∀ᵐ x ∂round n, |u x| ≤ 1) (hfB : ∀ᵐ x ∂round n, |f x| ≤ 1) :
    let V x := u x^2+f x^2
    let dV x := (2*u x) • du x+(2*f x) • df x
    VolumeHOne V dV ∧ Integrable (weakFisherDensity A V dV) (weighted ρ) ∧
    (∫ x,weakFisherDensity A V dV x ∂weighted ρ) ≤
      4*((∫ x,⟪A x (du x),du x⟫_ℝ ∂weighted ρ)+(∫ x,⟪A x (df x),df x⟫_ℝ ∂weighted ρ)) := by
  let τ := weighted ρ
  let V x := u x^2+f x^2
  let dV x := (2*u x) • du x+(2*f x) • df x
  have hU := volumeHOne_mul_bounded hu hu zero_le_one zero_le_one huB huB
  have hF := volumeHOne_mul_bounded hf hf zero_le_one zero_le_one hfB hfB
  have hV : VolumeHOne V dV := by
    have hh := volumeHOne_add hU hF
    refine volumeHOne_congr_ae hh (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change u x*u x+f x*f x = _
      simp only [V,pow_two]
    · change (u x • du x+u x • du x)+(f x • df x+f x • df x) = _
      rw [← add_smul,← add_smul,← two_mul,← two_mul]
  let W := weakFisherDensity A V dV
  let X x := ⟪A x (du x),du x⟫_ℝ
  let Y x := ⟪A x (df x),df x⟫_ℝ
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hdu := hu.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hdf := hf.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hAdmis := h.2.2.1.2.2.2.1
  have hBound := hAdmis.mono fun _ hx => Smoothing.admissible_norm_le hx
  have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAm : AEStronglyMeasurable A τ := h.2.1.continuous.aestronglyMeasurable
  have hA (v : Amb n → Amb n) (hm : AEStronglyMeasurable v τ) :
      AEStronglyMeasurable (fun x => ⟪A x (v x),v x⟫_ℝ) τ :=
    (hApply.comp_aestronglyMeasurable (hAm.prodMk hm)).inner hm
  have hInt {v : Amb n → Amb n} (hv : MemLp v 2 τ) :
      Integrable (fun x => ⟪A x (v x),v x⟫_ℝ) τ := by
    apply (hv.integrable_norm_pow (p := 2) (by norm_num)).mono' (hA _ hv.aestronglyMeasurable)
    filter_upwards [hBound] with x hx
    rw [Real.norm_eq_abs,pow_two]
    have hv' : ‖A x (v x)‖ ≤ ‖v x‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (v x)))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
  have hX : Integrable X τ := hInt hdu
  have hY : Integrable Y τ := hInt hdf
  have hW : AEStronglyMeasurable W τ := by
    have hD := hV.2.1.aestronglyMeasurable.mono_ac hAC
    have hValue := hV.1.aestronglyMeasurable.mono_ac hAC
    exact ((hA dV hD).aemeasurable.div hValue.aemeasurable).aestronglyMeasurable
  have hPt : ∀ᵐ x ∂τ, 0 ≤ W x ∧ W x ≤ 4*(X x+Y x) := by
    filter_upwards [hAdmis] with x hx
    have hPos := hx.2.2.1
    exact ⟨div_nonneg (hPos _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      fisher_two_squares (A x) hPos (u x) (f x) (du x) (df x)⟩
  have hWI : Integrable W τ := ((hX.add hY).const_mul 4).mono' hW
    (hPt.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hB := integral_mono_ae hWI ((hX.add hY).const_mul 4) (hPt.mono fun _ hx => hx.2)
  change (∫ x,W x ∂τ) ≤ ∫ x,4*(X x+Y x) ∂τ at hB
  rw [integral_const_mul,integral_add hX hY] at hB
  exact ⟨hV,hWI,hB⟩

end YauGap.Endpoint
