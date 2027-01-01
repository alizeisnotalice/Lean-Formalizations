module

public import Gap.Recovery.WeakClippedBudgetMeasurable
public import Gap.Recovery.WeakRecoveryTensorCosts
public import Gap.Recovery.WeakChargePotentialVolume
public import Gap.Recovery.WeakNormalHeatBudget
public import Gap.Recovery.RecoveryClippedVolumeBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat Endpoint
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι]

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

omit [MeasurableSpace ι] in
private theorem weakInitial_jet_of_slice (J : L.WeakRecoveryJets hn g) (i : ι) {t : ℝ}
    (ht : 0 < t) :
    VolumeFixedHilbertHOne (fun x => weakInitialLocalField J (i,t,0,x))
      (weakInitialDerivative J i t) := by
  let U := closedRecoveryPrimitive hn ht.le (J.source i t)
  let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
  let F := fun x => Real.sqrt t • sphereBivector n x (roundH2Gradient W x)
  let D := fun x j => Real.sqrt t • fixedBivectorJet x (roundH2Gradient W x) (roundH2Hess W x)
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)
  obtain ⟨hF,hD,V,hV,hM,hE⟩ := roundH2_fixedBivector_jet hn W (Real.sqrt t)
  obtain ⟨hG,hH⟩ := weakInitial_jet_repr J i ht
  have hF' : F =ᵐ[round n] fun x => weakInitialLocalField J (i,t,0,x) :=
    hG.mono fun x hx => by
      change _ = weakInitialLocalField J (i,t,0,x)
      rw [weakInitialLocalField_indep_fraction J i t 0 x,hx]
  have hD' (j : Fin (n+2)) : (fun x => D x j) =ᵐ[round n] fun x => weakInitialDerivative J i t x j := by
    filter_upwards [hG,hH] with x hx hy
    change _ = Real.sqrt t • fixedBivectorJet x (weakInitialValue J i t x) (weakInitialHess J i t x)
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)
    rw [hx,hy]
  refine ⟨hF.ae_eq hF',fun j => (hD j).ae_eq (hD' j),V,hV,?_,?_⟩
  · exact hM.congr fun k => integral_congr_ae (hF'.mono fun x hx => congrArg (fun z => ‖V k x-z‖^2) hx)
  · exact fun j => (hE j).congr fun k => integral_congr_ae ((hD' j).mono fun x hx => congrArg
      (fun z => ‖fderiv ℝ (V k) x (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ j))-z‖^2) hx)

set_option maxHeartbeats 1150000 in
/-- Weak clipped volume budgets derived from the original local energies,
the corrected tensor, and the genuine forward common source. -/
theorem weak_local_clipped_volume_budgets (hn₂ : 2 ≤ n) (J : L.WeakRecoveryJets hn g)
    {A : Amb n → End n} (hPair : SmoothPair L.ρ A)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (i : ι) {t h D B : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hh : 0 < h) (hD : 0 ≤ D)
    (hb : ContDiff ℝ ∞ (L.b i)) (hg : Measurable (g i t))
    (hgB : ∀ x,‖x‖ = Real.sqrt n → L.ρ x*|g i t x| ≤ B)
    (hβm : Measurable (β i t)) (hβ : VolumeHOne (β i t) (dβ i t))
    (hBox : ∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    (hLocal : ∀ᵐ x ∂(round n).restrict {x | 0 < β i t x},L.b i x = g i t x)
    {V : Amb n → ℝ} (hV : Measurable V) (hVI : Integrable V (weighted L.ρ))
    (hVP : ∀ᵐ x ∂weighted L.ρ,0 ≤ V x)
    (hZero : ∀ᵐ x ∂weighted L.ρ,V x = 0 → g i t x = 0)
    (hRatio : Integrable (fun x => (g i t x)^2/V x) (weighted L.ρ))
    (hSource : ∀ w ∈ Ioc 0 t,∀ y,‖y‖ = Real.sqrt n →
      (∫ x,kernel n (w/3) x y ∂((weighted L.ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤
        (D*L.s/t)*(w/t)^(-(51/100) : ℝ))
    (hFull : ∀ y,‖y‖ = Real.sqrt n →
      (∫ x,kernel n t x y ∂((weighted L.ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D*L.s/t) :
    let Q := ∫ x,(g i t x)^2/V x ∂weighted L.ρ
    let C := 8*L.localizedGradientCost β i t+
      (6*t)*(L.detectorOriginal A β (i,t,1,())+weakRemainderCost J A i t t)+
      (8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D*Q
    weakClippedMassCost J β h i t ≤ ENNReal.ofReal C ∧
      weakClippedEnergy J β dβ h i t ≤ ENNReal.ofReal
        (8*(h^(-1/16 : ℝ))^2*L.s*(∫ x,‖dβ i t x‖^2 ∂round n)+8*C) := by
  intro Q C
  let X := {x | 0 < β i t x}
  let Z := correctedTensor L.ρ A L.s (L.f i) (L.b i)
  let U := closedRecoveryPrimitive hn ht.le (J.source i t)
  let S := tensorRotationHeat hn t.toNNReal (normalChargeTensor L.ρ A (g i t))
  let R := fun x => roundH2Hess U x+normalChargeTensor L.ρ A (g i t) x-S x
  let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
  let ν := (round n).restrict X
  have hν : ν ≪ round n := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hAbs (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |L.ρ x*g i t x| ≤ B := by
    rw [abs_mul,abs_of_nonneg (hPair.2.2.2 x hx).1.le]
    exact hgB x hx
  have hVolField := weak_local_field_volume hn₂ hPair (L.f_smooth i) hb hg (J.source i t) hAbs
    L.scale_pos ht ht₁ hLocal
  have hPot := actual_charge_potential_volume_weak hn hPair hg (J.source i t) hV hVI hVP hZero hRatio
    L.scale_pos ht hD hSource
  have hNorm := weak_normal_charge_heat_budget hn hPair hg (J.source i t) hgB hV hVI hVP hZero hRatio
    ht (show 0 ≤ D*L.s/t by have hs := L.scale_pos; positivity) hFull
  have hR' : (∫ x,hsSq (R x) ∂round n) =
      ∫ x,hsSq (weakRemainderTensor J A i t t x) ∂round n :=
    integral_congr_ae ((weakRemainderTensor_ae_repr J A i t ht.le).symm.mono fun x hx => congrArg hsSq hx)
  obtain ⟨hG,hH⟩ := weakInitial_jet_repr J i ht
  have hF (x : Amb n) : weakInitialLocalField J (i,t,0,x) =
      Real.sqrt t • sphereBivector n x (weakInitialValue J i t x) :=
    weakInitialLocalField_indep_fraction J i t 0 x
  have hVol (x : Amb n) : ‖weakInitialLocalField J (i,t,0,x)‖^2 =
      ‖Real.sqrt t • sphereBivector n x (weakInitialValue J i t x)‖^2 := congrArg (fun y => ‖y‖^2) (hF x)
  have hMassEq : (∫ x,‖weakInitialLocalField J (i,t,0,x)‖^2 ∂ν) =
      ∫ x,‖Real.sqrt t • sphereBivector n x (roundH2Gradient W x)‖^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hν.ae_le hG] with x hx
    rw [hVol x,hx]
  have hGradEq : (∫ x,∑ j,‖weakInitialDerivative J i t x j‖^2 ∂ν) =
      ∫ x,∑ j,‖Real.sqrt t • fixedBivectorJet x (roundH2Gradient W x) (roundH2Hess W x)
        (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)‖^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hν.ae_le hG,hν.ae_le hH] with x hx hy
    apply Finset.sum_congr rfl
    intro j _
    unfold weakInitialDerivative
    rw [hx,hy]
  have hC : (L.s/t)*(∫ x,‖weakInitialLocalField J (i,t,0,x)‖^2 ∂ν)+
      L.s*(∫ x,∑ j,‖weakInitialDerivative J i t x j‖^2 ∂ν) ≤ C := by
    rw [hMassEq,hGradEq]
    refine hVolField.trans ?_
    dsimp only at hPot hNorm ⊢
    change 8*(L.s*(∫ x,‖gradS (L.f i) x‖^2 ∂ν)+L.s⁻¹*(∫ x,‖roundH2Gradient U x‖^2 ∂round n))+
      (6*t/L.s)*((∫ x,hsSq (Z x) ∂ν)+(∫ x,hsSq (R x) ∂round n)+(∫ x,hsSq (S x) ∂round n)) ≤ C
    have hNs := mul_le_mul_of_nonneg_left hNorm
      (show 0 ≤ 6*t/L.s by have hs := L.scale_pos; positivity)
    have hCancel : (6*t/L.s)*(D*L.s/t*Q) = 6*D*Q := by
      have hs := L.scale_pos
      field_simp <;> ring
    rw [hCancel] at hNs
    unfold C
    rw [hR']
    let A₀ := L.s*(∫ x,‖gradS (L.f i) x‖^2 ∂ν)
    let B₀ := L.s⁻¹*(∫ x,‖roundH2Gradient U x‖^2 ∂round n)
    let Z₀ := ∫ x,hsSq (Z x) ∂ν
    let R₀ := ∫ x,hsSq (weakRemainderTensor J A i t t x) ∂round n
    let S₀ := ∫ x,hsSq (S x) ∂round n
    let D₀ := chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)*D
    have hB₀ : B₀ ≤ D₀*Q := by
      change L.s⁻¹*(∫ x,‖roundH2Gradient U x‖^2 ∂round n) ≤ _
      simpa only [one_div,D₀,Q] using hPot
    have hS₀ : (6*t/L.s)*S₀ ≤ 6*D*Q := hNs
    change 8*(A₀+B₀)+(6*t/L.s)*(Z₀+R₀+S₀) ≤
      8*A₀+(6*t)*(L.s⁻¹*Z₀+L.s⁻¹*R₀)+(8*chargePotentialObservationConstant*(2:ℝ)^(51/100 : ℝ)+6)*D*Q
    calc
      _ = 8*A₀+6*t*(L.s⁻¹*Z₀+L.s⁻¹*R₀)+(8*B₀+(6*t/L.s)*S₀) := by
        simp only [div_eq_mul_inv]; ring
      _ ≤ 8*A₀+6*t*(L.s⁻¹*Z₀+L.s⁻¹*R₀)+(8*(D₀*Q)+6*D*Q) :=
        add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hB₀ (by norm_num)) hS₀) _
      _ = _ := by unfold D₀; ring
  have hRaw := weakInitial_jet_of_slice J i ht
  have hClip := weak_clipped_field_volume hβ hβm hBox hRaw (Real.rpow_pos_of_pos hh (-1/16 : ℝ)) L.scale_pos ht
  have hMass₀ : 0 ≤ (L.s/t)*(∫ x,‖weakInitialLocalField J (i,t,0,x)‖^2 ∂ν) :=
    mul_nonneg (div_nonneg L.scale_pos.le ht.le) (integral_nonneg fun _ => sq_nonneg _)
  have hEnergy₀ : 0 ≤ L.s*(∫ x,∑ j,‖weakInitialDerivative J i t x j‖^2 ∂ν) :=
    mul_nonneg L.scale_pos.le (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨ENNReal.ofReal_le_ofReal (hClip.2.1.trans ?_),ENNReal.ofReal_le_ofReal (hClip.2.2.trans ?_)⟩
  · linarith only [hC,hEnergy₀]
  · linarith only [hC,hMass₀]

end RecoveryGradientList

end YauGap.Recovery
