module

public import Gap.Geometry.CommonWeakCurrent
public import Gap.Geometry.CommonSquareCutoffFisher

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 650000 in
/-- On the active region of a bare marker or amplitude, the complementary
Fisher term is paid by its intrinsic derivative and the localized original
amplitude derivative. This also proves integrability of the actual real
ratio, with the prescribed value zero off the active region. -/
theorem phase_normalized_fisher_cost (pair : SmoothPair ρ A)
    {W ξ : Amb n → ℝ} {dm df d : Amb n → Amb n} {E : Set (Amb n)}
    (hE : MeasurableSet E) {b N : ℝ} (hb : 0 < b)
    (hW : AEStronglyMeasurable W (weighted ρ))
    (hFloor : ∀ᵐ x ∂weighted ρ, x ∈ E → b ≤ W x)
    (hξ : AEStronglyMeasurable ξ (weighted ρ)) (hξB : ∀ᵐ x ∂weighted ρ, |ξ x| ≤ N)
    (hm : MemLp dm 2 (weighted ρ)) (hf : MemLp df 2 (weighted ρ))
    (hGrad : d =ᵐ[weighted ρ] fun x => dm x-ξ x • df x)
    (hSupp : ∀ᵐ x ∂weighted ρ, x ∉ E → d x=0) :
    Integrable (currentFisher A d W) (weighted ρ) ∧
      (∫ x,currentFisher A d W x ∂weighted ρ) ≤
        (2/b)*(∫ x in E,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)+
        (2*N^2/b)*(∫ x in E,⟪A x (df x),df x⟫_ℝ ∂weighted ρ) := by
  let τ := weighted ρ
  let q (u : Amb n → Amb n) x := ⟪A x (u x),u x⟫_ℝ
  let Q x := (2/b)*q dm x+(2*N^2/b)*q df x
  let D := currentFisher A d W
  have happly : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAm : AEStronglyMeasurable A τ := pair.2.1.continuous.aestronglyMeasurable
  have hQm {u : Amb n → Amb n} (hu : AEStronglyMeasurable u τ) : AEStronglyMeasurable (q u) τ :=
    (happly.comp_aestronglyMeasurable (hAm.prodMk hu)).inner hu
  have hd : AEStronglyMeasurable d τ :=
    (hm.aestronglyMeasurable.sub (hξ.smul hf.aestronglyMeasurable)).congr hGrad.symm
  have hD : AEStronglyMeasurable D τ := ((hQm hd).aemeasurable.div hW.aemeasurable).aestronglyMeasurable
  have hPSD := pair.2.2.1.2.2.2.1
  have hInt {u : Amb n → Amb n} (hu : MemLp u 2 τ) : Integrable (q u) τ := by
    apply (hu.integrable_norm_pow (p := 2) (by norm_num)).mono' (hQm hu.aestronglyMeasurable)
    filter_upwards [hPSD] with x hx
    change ‖⟪A x (u x),u x⟫_ℝ‖ ≤ ‖u x‖^2
    rw [Real.norm_of_nonneg (hx.2.2.1 _)]
    exact hx.2.2.2.1 _
  have hQ : Integrable Q τ := ((hInt hm).const_mul _).add ((hInt hf).const_mul _)
  have hDom : ∀ᵐ x ∂τ, 0 ≤ D x ∧ D x ≤ E.indicator Q x := by
    filter_upwards [hPSD,hFloor,hξB,hGrad,hSupp] with x hx hFx hBx hGx hSx
    by_cases hxE : x ∈ E
    · have hWpos := hb.trans_le (hFx hxE)
      refine ⟨div_nonneg (hx.2.2.1 _) hWpos.le,?_⟩
      rw [Set.indicator_of_mem hxE]
      change ⟪A x (d x),d x⟫_ℝ/W x ≤ (2/b)*q dm x+(2*N^2/b)*q df x
      have hC := stress_energy_two_term hx.2.2.1 (dm x) (df x) 1 (-ξ x)
      rw [one_smul,neg_smul,← sub_eq_add_neg,← hGx,one_pow,mul_one,neg_sq] at hC
      have hξ₂ := pow_le_pow_left₀ (abs_nonneg _) hBx 2
      rw [sq_abs] at hξ₂
      calc
        _ ≤ ⟪A x (d x),d x⟫_ℝ/b :=
          div_le_div_of_nonneg_left (hx.2.2.1 _) hb (hFx hxE)
        _ ≤ (2*q dm x+2*(ξ x)^2*q df x)/b := div_le_div_of_nonneg_right hC hb.le
        _ ≤ (2*q dm x+2*N^2*q df x)/b :=
          div_le_div_of_nonneg_right
            (add_le_add_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ₂ (by norm_num : (0:ℝ) ≤ 2)) (hx.2.2.1 (df x))) (2*q dm x)) hb.le
        _ = _ := by ring
    · simp [D,currentFisher,hSx hxE,Set.indicator_of_notMem hxE]
  have hDint : Integrable D τ := (hQ.indicator hE).mono' hD (hDom.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  refine ⟨hDint,?_⟩
  have hu := integral_mono_ae hDint (hQ.indicator hE) (hDom.mono fun _ hx => hx.2)
  rw [integral_indicator hE] at hu
  change _ ≤ ∫ x in E,(2/b)*q dm x+(2*N^2/b)*q df x ∂τ at hu
  simpa only [integral_add ((hInt hm).const_mul (2/b)).restrict
    ((hInt hf).const_mul (2*N^2/b)).restrict, integral_const_mul] using hu

end YauGap.Endpoint
