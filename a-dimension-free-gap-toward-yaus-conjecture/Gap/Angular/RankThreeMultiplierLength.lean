module

public import Gap.Angular.RankThreeLength
public import Gap.Angular.LocalCaccioppoli
public import Gap.Geometry.RankThreeTimeDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- A local scalar multiplier estimate gives the same local multiplier
on the length of a smooth physical three-tensor. An arbitrarily small
positive regularization permits the use of smooth scalar tests. -/
theorem rankThree_local_multiplier_length (hn : 0 < n) {t C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (S : Set (Amb n))
    {dξ : Amb n → Amb n} (hd : MemLp dξ 2 (round n))
    (hMul : ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x, x ∉ S → η x = 0) →
      (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤ C*(∫ x,t⁻¹*(η x)^2+‖gradS η x‖^2 ∂round n))
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : ∀ x, x ∉ S → χ x = 0)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) :
    (∫ x,(χ x)^2*‖V x‖^2*‖dξ x‖^2 ∂round n) ≤ C*
      (∫ x,(t⁻¹*(χ x)^2+2*‖gradS χ x‖^2)*‖V x‖^2
        +2*(χ x)^2*rankThreeGradientSq V x ∂round n) := by
  let μ := round n
  let a x := t⁻¹*(χ x)^2+2*‖gradS χ x‖^2
  let B := ∫ x,a x ∂μ
  let H x := a x*‖V x‖^2+2*(χ x)^2*rankThreeGradientSq V x
  have ha : Continuous a := ((hχ.continuous.pow 2).const_mul _).add
    (((contDiff_gradS hχ).continuous.norm.pow 2).const_mul _)
  have ha₀ (x : Amb n) : 0 ≤ a x := by unfold a; positivity
  have hB : 0 ≤ B := integral_nonneg ha₀
  have hH : Continuous H := (ha.mul (hV.continuous.norm.pow 2)).add
    (((hχ.continuous.pow 2).const_mul _).mul (rankThreeGradientSq_continuous hV))
  have hVol := isotropic_round_stress hn
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(C*B+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let z := regularizedLength δ V
  have hz : ContDiff ℝ ∞ z := regularizedLength_smooth hδ hV
  let η := χ*z
  have hη : ContDiff ℝ ∞ η := hχ.mul hz
  have hSupp' (x : Amb n) (hx : x ∉ S) : η x = 0 := by
    change χ x*z x = 0
    rw [hSupp x hx,zero_mul]
  have hζ : Continuous (fun x ↦ (χ x)^2*‖V x‖^2) :=
    (hχ.continuous.pow 2).mul (hV.continuous.norm.pow 2)
  obtain ⟨L,hL⟩ := norm_ae_bounded_round (round_support n) hζ.continuousOn
  obtain ⟨L',hL'⟩ := norm_ae_bounded_round (round_support n) (hη.continuous.pow 2).continuousOn
  have hdI := hd.integrable_norm_pow (by norm_num)
  have hDown : (∫ x,(χ x)^2*‖V x‖^2*‖dξ x‖^2 ∂μ) ≤ ∫ x,(η x)^2*‖dξ x‖^2 ∂μ := by
    apply integral_mono_ae (hdI.bdd_mul hζ.aestronglyMeasurable hL)
      (hdI.bdd_mul ((hη.continuous.pow 2).aestronglyMeasurable) hL')
    exact ae_of_all μ fun x ↦ by
      change (χ x)^2*‖V x‖^2*‖dξ x‖^2 ≤ (χ x*z x)^2*‖dξ x‖^2
      rw [mul_pow,regularizedLength_sq hδ.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (sq_nonneg _)) (sq_nonneg _)
  have hUp : (∫ x,t⁻¹*(η x)^2+‖gradS η x‖^2 ∂μ) ≤ (∫ x,H x ∂μ)+δ*B := by
    rw [← integral_const_mul,← integral_add (hVol.integrable hH) ((hVol.integrable ha).const_mul δ)]
    apply integral_mono_ae (hVol.integrable (((hη.continuous.pow 2).const_mul _).add
      ((contDiff_gradS hη).continuous.norm.pow 2))) ((hVol.integrable hH).add ((hVol.integrable ha).const_mul δ))
    filter_upwards [round_support n] with x hx
    have hG := regularized_rankThree_length_gradSq_le hn hδ hV hT hx
    have hProd : gradS η x = z x • gradS χ x+χ x • gradS z x := gradS_product_apply hχ hz x
    let p := z x • gradS χ x
    let q := χ x • gradS z x
    have hN := sq_nonneg ‖p-q‖
    rw [norm_sub_sq_real] at hN
    have hSum : ‖p+q‖^2 ≤ 2*‖p‖^2+2*‖q‖^2 := by
      rw [norm_add_sq_real]
      linarith only [hN]
    have hNorm (r : ℝ) (g : Amb n) : ‖r • g‖^2 = r^2*‖g‖^2 := by
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hp : ‖p‖^2 = (‖V x‖^2+δ)*‖gradS χ x‖^2 := by
      rw [show p = _ from rfl,hNorm,regularizedLength_sq hδ.le]
    have hq : ‖q‖^2 ≤ (χ x)^2*rankThreeGradientSq V x := by
      rw [show q = _ from rfl,hNorm]
      exact mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    have hGrad := hSum.trans (add_le_add (mul_le_mul_of_nonneg_left hp.le (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)))
    change t⁻¹*(χ x*z x)^2+‖gradS η x‖^2 ≤ H x+δ*a x
    rw [hProd,mul_pow,regularizedLength_sq hδ.le]
    refine (add_le_add_right hGrad _).trans_eq ?_
    unfold a H
    ring
  have hResult := hDown.trans ((hMul hη hSupp').trans (mul_le_mul_of_nonneg_left hUp hC))
  have hδbound : C*(δ*B) ≤ ε := by
    unfold δ
    rw [← mul_div_right_comm,← mul_div_assoc,div_le_iff₀ (show 0 < C*B+1 by positivity)]
    nlinarith only [hε]
  change _ ≤ C*(∫ x,H x ∂μ)+ε
  linarith only [hResult,hδbound]

end YauGap.Geometry
