module

public import Gap.Recovery.RecoveryClippedMassBudget
public import Gap.Recovery.LocalChargeSeparation
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ}

theorem recovery_gradS_sub {f U : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (x : Amb n) :
    gradS (f-U) x = gradS f x-gradS U x := by
  have hn : ContDiff ℝ ∞ (-U) := hU.neg
  rw [sub_eq_add_neg,gradS_add (g := -U) hf hn]
  rw [show -U = (-1:ℝ) • U from (neg_one_smul ℝ U).symm]
  change gradS f x+gradS ((-1:ℝ) • U) x = _
  rw [gradS_const_smul,neg_one_smul,sub_eq_add_neg]

/-- The two volume costs of the clipped field are derived from the
actual local corrected tensor estimate. Only the local original
corrected Hessian enters the right hand side. -/
theorem actual_clipped_local_volume_budgets {ι : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] (L : RecoveryGradientList n ι)
    (hn : 2 ≤ n) {A : Amb n → End n} (hPair : SmoothPair L.ρ A)
    (g β : ι → ℝ → Amb n → ℝ) (i : ι) {V : Amb n → ℝ} (hV : Measurable V)
    (hVInt : Integrable V (weighted L.ρ)) (hPos : ∀ᵐ x ∂weighted L.ρ, 0 ≤ V x)
    {h t D : ℝ} (hh : 0 < h) (ht : 0 < t) (ht₁ : t ≤ 1) (hD : 0 ≤ D)
    (hg : ContDiff ℝ ∞ (g i t)) (hβ : ContDiff ℝ ∞ (β i t))
    (hb : ContDiff ℝ ∞ (L.b i))
    (hβBounds : ∀ᵐ x ∂round n, 0 ≤ β i t x ∧ β i t x ≤ 1)
    (hgZero : ∀ᵐ x ∂weighted L.ρ, V x = 0 → g i t x = 0)
    (hRatio : Integrable (fun x => g i t x^2/V x) (weighted L.ρ))
    (hLocal : ∀ x, ‖x‖ = Real.sqrt n → 0 < β i t x → L.b i x = g i t x)
    (hSource : ∀ w ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n (w/3) x y ∂((weighted L.ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D*L.s/t)*(w/t)^(-(51/100) : ℝ))
    (hFull : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n t x y ∂((weighted L.ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D*L.s/t) :
    let hn₀ : 0 < n := by omega
    let U := L.s⁻¹ • recoveryHeatPrimitive hn₀ (fun x => L.ρ x*g i t x) t
    let Z := correctedTensor L.ρ A L.s (L.f i) (L.b i)
    let R := correctedTensor L.ρ A L.s U (g i t) -
      tensorRotationHeat hn₀ (Real.toNNReal t) (normalChargeTensor L.ρ A (g i t))
    let W := {x | 0 < β i t x}
    let C := 8*L.s*(∫ x in W,‖gradS (L.f i) x‖^2 ∂round n) +
      (6*t/L.s)*((∫ x in W,hsSq (Z x) ∂round n)+(∫ x,hsSq (R x) ∂round n)) +
        (8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D*
          (∫ x,g i t x^2/V x ∂weighted L.ρ)
    L.clippedMassCost hn₀ g β h i t ≤ ENNReal.ofReal C ∧
      L.clippedEnergy hn₀ g β h i t ≤
        ENNReal.ofReal (8*(h^(-1/16 : ℝ))^2*L.s*(∫ x,‖gradS (β i t) x‖^2 ∂round n)+8*C) := by
  let hn₀ : 0 < n := by omega
  let U := L.s⁻¹ • recoveryHeatPrimitive hn₀ (fun x => L.ρ x*g i t x) t
  let Φ := fun x => Real.sqrt t • sphereBivector n x (gradS (L.f i-U) x)
  let y := fun x => L.initialLocalField hn₀ g (i,t,0,x)
  let Y := fun x => L.clippedField hn₀ g β h (i,t,0,x)
  let B := {x | 0 < β i t x}
  let κ := (round n).restrict B
  let K := h^(-1/16 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos hh _
  have hF : ContDiff ℝ ∞ (fun x => L.ρ x*g i t x) := hPair.1.mul hg
  have hU : ContDiff ℝ ∞ U := (recoveryHeatPrimitive_smooth hn₀ hF t).const_smul L.s⁻¹
  have hURep (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      U x = L.s⁻¹*Endpoint.roundHeatPrimitive n t (fun y => L.ρ y*g i t y) x := by
    change L.s⁻¹*recoveryHeatPrimitive hn₀ (fun x => L.ρ x*g i t x) t x = _
    rw [recoveryHeatPrimitive_value hn₀ hF.continuous ht hx]
  have hY₀ : Φ = y := by
    funext x
    change Real.sqrt t • sphereBivectorCLM n x (gradS (L.f i-U) x) =
      Real.sqrt t • sphereBivectorCLM n x (gradS (L.f i) x) -
        (Real.sqrt t/L.s) • sphereBivectorCLM n x
          (gradS (recoveryHeatPrimitive hn₀ (fun x => L.ρ x*g i t x) t) x)
    rw [recovery_gradS_sub (L.f_smooth i) hU,map_sub,smul_sub]
    unfold U
    rw [gradS_const_smul,map_smul,smul_smul,div_eq_mul_inv]
  have hB : MeasurableSet B := measurableSet_lt measurable_const hβ.continuous.measurable
  have hy : ContDiff ℝ ∞ y := by
    rw [← hY₀]
    let H : Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
      ((Real.sqrt 2)⁻¹ • (TensorProduct.mkL ℝ (Amb n) (Amb n) -
          (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
        ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
    change ContDiff ℝ ∞ (fun x => Real.sqrt t • H x (gradS (L.f i-U) x))
    exact (H.contDiff.clm_apply (contDiff_gradS ((L.f_smooth i).sub hU))).const_smul (Real.sqrt t)
  have hEst := actual_local_charge_separation hn hPair (L.f_smooth i) hU hb hg hV hVInt hPos hgZero hRatio
    L.scale_pos ht ht₁ hD hB (fun x hx hxs => hLocal x hxs hx) hURep hSource hFull
  dsimp only at hEst
  change (∫ x,(L.s/t)*‖Φ x‖^2+L.s*fixedSpaceGradientEnergy Φ x ∂κ) ≤ _ at hEst
  rw [hY₀] at hEst
  have hI : Integrable (fun x => (L.s/t)*‖y x‖^2) κ :=
    ((Smoothing.round_param n).integrable (hy.continuous.norm.pow 2)).restrict.const_mul _
  have hJ : Integrable (fun x => L.s*fixedSpaceGradientEnergy y x) κ :=
    ((Smoothing.round_param n).integrable (fixedSpaceGradientEnergy_continuous hy)).restrict.const_mul _
  rw [integral_add hI hJ,integral_const_mul,integral_const_mul] at hEst
  have hI₀ : 0 ≤ (L.s/t)*(∫ x,‖y x‖^2 ∂κ) := mul_nonneg (div_nonneg L.scale_pos.le ht.le)
    (integral_nonneg fun _ => sq_nonneg _)
  have hJ₀ : 0 ≤ L.s*(∫ x,fixedSpaceGradientEnergy y x ∂κ) := mul_nonneg L.scale_pos.le
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hClip := clipped_charge_field_integral (n := n) hβ hy hβBounds hK L.scale_pos ht
  dsimp only at hClip ⊢
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact hClip.1.trans ((le_add_of_nonneg_right hJ₀).trans hEst)
  · apply ENNReal.ofReal_le_ofReal
    have hG := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hI₀).trans hEst)
      (by norm_num : (0:ℝ) ≤ 8)
    refine hClip.2.trans ?_
    convert add_le_add_right hG
      (8*K^2*L.s*(∫ x,‖gradS (β i t) x‖^2 ∂round n)) using 1 <;> ring

end YauGap.Recovery
