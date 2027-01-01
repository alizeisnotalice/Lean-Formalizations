module

public import Gap.Recovery.ChargeLocalFieldEnergy
public import Gap.Angular.SampledCurlSource

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- Integrated local derivative energy for (M:33), retaining the region of
agreement of the two charges. The corrected and transported tensor costs
are spherical volume integrals. -/
theorem actual_charge_local_field_energy (hn : 2 ≤ n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {f U b g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hLocal : ∀ x ∈ B, ‖x‖ = Real.sqrt n → b x = g x) :
    let Q := tensorRotationHeat (by omega : 0 < n) (Real.toNNReal t)
    let S := Q (normalChargeTensor ρ A g)
    let Z := correctedTensor ρ A s f b
    let R := correctedTensor ρ A s U g-S
    let Y := gradS (f-U)
    let Φ := fun w => Real.sqrt t • sphereBivector n w (Y w)
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (∫ x, (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ∂(round n).restrict B) ≤
      8*(s*(∫ x,‖gradS f x‖^2 ∂(round n).restrict B) + s*(∫ x,‖gradS U x‖^2 ∂round n)) +
        (6*t/s)*((∫ x,hsSq (Z x) ∂(round n).restrict B)+(∫ x,hsSq (R x) ∂round n) + (∫ x,hsSq (S x) ∂round n)) := by
  have hn₀ : 0 < n := by omega
  dsimp only
  let S := tensorRotationHeat hn₀ t.toNNReal (normalChargeTensor ρ A g)
  let Z := correctedTensor ρ A s f b
  let R := correctedTensor ρ A s U g-S
  let Y := gradS (f-U)
  let Φ := fun w => Real.sqrt t • sphereBivector n w (Y w)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let ν := (round n).restrict B
  have hY : ContDiff ℝ ∞ Y := contDiff_gradS (hf.sub hU)
  have hΦ : ContDiff ℝ ∞ Φ := by
    let L : Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
      ((Real.sqrt 2)⁻¹ •
        (TensorProduct.mkL ℝ (Amb n) (Amb n) - (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
          ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
    change ContDiff ℝ ∞ (fun x => Real.sqrt t • L x (Y x))
    exact (L.contDiff.clm_apply hY).const_smul (Real.sqrt t)
  have hGa : Integrable (fun x => ‖gradS f x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((contDiff_gradS hf).continuous.norm.pow 2)
  have hGu : Integrable (fun x => ‖gradS U x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((contDiff_gradS hU).continuous.norm.pow 2)
  have hS := tensorRotationHeat_contDiff hn₀ t.toNNReal (normalChargeTensor_smooth h hg)
  have hCorrected {v q : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) (hq : ContDiff ℝ ∞ q) :
      Continuous (correctedTensor ρ A s v q) :=
    ((contDiff_covD (contDiff_gradS hv)).continuous.const_smul s).add
      ((h.1.continuous.mul hq.continuous).smul (continuous_complement h.2.1.continuous))
  have hZ := hCorrected hf hb
  have hR := (hCorrected hU hg).sub hS.continuous
  have hZi : Integrable (fun x => hsSq (Z x)) (round n) :=
    (Smoothing.round_param n).integrable (continuous_hsSq.comp hZ)
  have hRi : Integrable (fun x => hsSq (R x)) (round n) :=
    (Smoothing.round_param n).integrable (continuous_hsSq.comp hR)
  have hSi : Integrable (fun x => hsSq (S x)) (round n) :=
    (Smoothing.round_param n).integrable (continuous_hsSq.comp hS.continuous)
  have hDer : Continuous (fun x => ∑ i, ‖fderiv ℝ Φ x (proj x (e i))‖^2) := by
    apply continuous_finsetSum _
    intro i _
    exact ((hΦ.continuous_fderiv (by simp)).clm_apply
      (contDiff_proj.continuous.clm_apply continuous_const)).norm.pow 2
  have hI : Integrable (fun x => (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2)) ν :=
    ((Smoothing.round_param n).integrable ((continuous_const.mul (hΦ.continuous.norm.pow 2)).add
      (continuous_const.mul hDer))).restrict
  have hGuν : (∫ x, ‖gradS U x‖^2 ∂ν) ≤ ∫ x, ‖gradS U x‖^2 ∂round n :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hGu
  have hRν : (∫ x, hsSq (R x) ∂ν) ≤ ∫ x, hsSq (R x) ∂round n :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hRi
  have hSν : (∫ x, hsSq (S x) ∂ν) ≤ ∫ x, hsSq (S x) ∂round n :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hSi
  have hnν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le (round_support n)
  have hBν : ∀ᵐ x ∂ν, x ∈ B := ae_restrict_mem hB
  change (∫ x, _ + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ∂ν) ≤ _
  calc
    _ ≤ ∫ x, (8*s)*(‖gradS f x‖^2+‖gradS U x‖^2) +
            (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) ∂ν := by
      have hP : ∀ᵐ x ∂ν, (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ≤
          (8*s)*(‖gradS f x‖^2+‖gradS U x‖^2) +
              (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) := by
        filter_upwards [hBν,hnν] with x hBx hx
        have hL := actual_charge_local_field_energy_pointwise hn (ρ := ρ) (A := A) hf hU hs ht hx (hLocal x hBx hx)
        change (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ≤ _ at hL
        refine hL.trans ?_
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
        apply mul_le_mul_of_nonneg_right _ hs.le
        linarith only [ht₁]
      exact integral_mono_ae hI (((hGa.add hGu).const_mul _).add
        (((hZi.add hRi).add hSi).const_mul _)).restrict hP
    _ ≤ _ := by
      have hIJ : (∫ x, (8*s)*(‖gradS f x‖^2+‖gradS U x‖^2) +
          (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) ∂ν) =
          (8*s)*((∫ x,‖gradS f x‖^2 ∂ν)+(∫ x,‖gradS U x‖^2 ∂ν)) +
          (6*t/s)*((∫ x,hsSq (Z x) ∂ν)+(∫ x,hsSq (R x) ∂ν)+(∫ x,hsSq (S x) ∂ν)) := by
        have h1 : Integrable (fun x => ‖gradS f x‖^2+‖gradS U x‖^2) ν := (hGa.add hGu).restrict
        have h2 : Integrable (fun x => hsSq (Z x)+hsSq (R x)+hsSq (S x)) ν :=
          ((hZi.add hRi).add hSi).restrict
        have h3 : Integrable (fun x => hsSq (Z x)+hsSq (R x)) ν := (hZi.add hRi).restrict
        have hEq := integral_add (h1.const_mul (8*s)) (h2.const_mul (6*t/s))
        simp only [integral_const_mul] at hEq
        refine hEq.trans ?_
        rw [integral_add (hGa.restrict (s := B)) hGu.restrict,
          integral_add h3 hSi.restrict,
          integral_add (hZi.restrict (s := B)) hRi.restrict]
      rw [hIJ]
      change _ ≤ 8*(s*(∫ x,‖gradS f x‖^2 ∂ν) + s*(∫ x,‖gradS U x‖^2 ∂round n)) +
        (6*t/s)*((∫ x,hsSq (Z x) ∂(round n).restrict B)+(∫ x,hsSq (R x) ∂round n)+(∫ x,hsSq (S x) ∂round n))
      have hhG := mul_le_mul_of_nonneg_left hGuν (show 0 ≤ 8*s by positivity)
      have hhT := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hRν (∫ x,hsSq (Z x) ∂ν)) hSν)
        (show 0 ≤ 6*t/s by positivity)
      linarith only [hhG,hhT]

end YauGap.Recovery
