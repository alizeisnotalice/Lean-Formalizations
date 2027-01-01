module

public import Gap.Recovery.WeakShortTimeBracket
public import Gap.Recovery.WeakLocalFieldVolume
public import Gap.Recovery.WeakClippedFieldVolume

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology ENNReal TensorProduct InnerProductSpace

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakRecoveryClippedJetsMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakRecoveryClippedJetsBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

def weakInitialValue (J : L.WeakRecoveryJets hn g) (i : ι) (t : ℝ) (x : Amb n) : Amb n :=
  gradS (L.f i) x-L.s⁻¹ • J.grad i (t,t) x

def weakInitialHess (J : L.WeakRecoveryJets hn g) (i : ι) (t : ℝ) (x : Amb n) : End n :=
  hessS (L.f i) x-L.s⁻¹ • J.hess i (t,t) x

def weakInitialDerivative (J : L.WeakRecoveryJets hn g) (i : ι) (t : ℝ) (x : Amb n)
    (j : Fin (n+2)) : FixedBivectors n :=
  Real.sqrt t • fixedBivectorJet x (weakInitialValue J i t x) (weakInitialHess J i t x)
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)

def weakClippedDerivative (J : L.WeakRecoveryJets hn g)
    (β : ι → ℝ → Amb n → ℝ) (dβ : ι → ℝ → Amb n → Amb n) (h : ℝ)
    (i : ι) (t : ℝ) (x : Amb n) (j : Fin (n+2)) : FixedBivectors n :=
  let k := h^(-1/16 : ℝ)
  let v := weakInitialLocalField J (i,t,0,x)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  β i t x • fderiv ℝ (radialDetector k) v (weakInitialDerivative J i t x j)+
    ⟪dβ i t x,e j⟫_ℝ • radialDetector k v

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakInitialLocalField_indep_fraction (J : L.WeakRecoveryJets hn g) (i : ι) (t r : ℝ)
    (x : Amb n) :
    weakInitialLocalField J (i,t,r,x) = Real.sqrt t • sphereBivector n x (weakInitialValue J i t x) := by
  let B := sphereBivectorCLM n x
  change Real.sqrt t • B (gradS (L.f i) x)-(Real.sqrt t/L.s) • B (J.grad i (t,t) x) =
    Real.sqrt t • B (gradS (L.f i) x-L.s⁻¹ • J.grad i (t,t) x)
  rw [map_sub,map_smul,smul_sub,smul_smul,div_eq_mul_inv]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakInitial_jet_repr (J : L.WeakRecoveryJets hn g) (i : ι) {t : ℝ} (ht : 0 < t) :
    let U := closedRecoveryPrimitive hn ht.le (J.source i t)
    let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
    (weakInitialValue J i t =ᵐ[round n] roundH2Gradient W) ∧
      weakInitialHess J i t =ᵐ[round n] roundH2Hess W := by
  intro U W
  have hU : closedRecoveryPrimitive hn (le_max_left 0 t) (J.source i t) = U := by
    let W₀ := fun r : NNReal => closedRecoveryPrimitive hn r.val_nonneg (J.source i t)
    change W₀ ⟨max 0 t,le_max_left _ _⟩ = W₀ ⟨t,ht.le⟩
    exact congrArg W₀ (NNReal.eq (max_eq_right ht.le))
  have hG := J.grad_repr i t t
  have hH := J.hess_repr i t t
  rw [hU] at hG hH
  have hG' := roundH2_difference_smooth_gradient (L.f_smooth i) L.s⁻¹ U
  have hH' := roundH2_difference_smooth_hess (L.f_smooth i) L.s⁻¹ U
  refine ⟨?_,?_⟩
  · filter_upwards [hG,hG'] with x hx hy
    change gradS (L.f i) x-L.s⁻¹ • J.grad i (t,t) x = roundH2Gradient W x
    rw [hx,hy]
  · filter_upwards [hH,hH'] with x hx hy
    change hessS (L.f i) x-L.s⁻¹ • J.hess i (t,t) x = roundH2Hess W x
    rw [hx,hy]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakClippedField_slice_jet (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} {dβ : ι → ℝ → Amb n → Amb n}
    (hβ : ∀ i t,VolumeHOne (β i t) (dβ i t))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h : ℝ} (hh : 0 < h) (i : ι) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    VolumeFixedHilbertHOne (fun x => weakClippedField J β h (i,t,r,x))
      (weakClippedDerivative J β dβ h i t) := by
  let U := closedRecoveryPrimitive hn ht.le (J.source i t)
  let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
  let F := fun x => Real.sqrt t • sphereBivector n x (roundH2Gradient W x)
  let D := fun x j => Real.sqrt t • fixedBivectorJet x (roundH2Gradient W x) (roundH2Hess W x)
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)
  have hF : VolumeFixedHilbertHOne F D := roundH2_fixedBivector_jet hn W (Real.sqrt t)
  have hK : 0 < h^(-1/16 : ℝ) := Real.rpow_pos_of_pos hh _
  have hj := weak_charge_clipped_jet hF (hβ i t) (hBox i t) hK
  obtain ⟨hG,hH⟩ := weakInitial_jet_repr J i ht
  have hV (q : ℝ) : F =ᵐ[round n] fun x => weakInitialLocalField J (i,t,q,x) :=
    hG.mono fun x hx => by
      change Real.sqrt t • sphereBivector n x (roundH2Gradient W x) = weakInitialLocalField J (i,t,q,x)
      rw [weakInitialLocalField_indep_fraction J i t q x,hx]
  have hD (j : Fin (n+2)) : (fun x => D x j) =ᵐ[round n] fun x => weakInitialDerivative J i t x j := by
    filter_upwards [hG,hH] with x hx hy
    change _ = Real.sqrt t • fixedBivectorJet x (weakInitialValue J i t x) (weakInitialHess J i t x)
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)
    rw [hx,hy]
  have hY : (fun x => β i t x • radialDetector (h^(-1/16 : ℝ)) (F x)) =ᵐ[round n]
      (fun x => weakClippedField J β h (i,t,r,x)) :=
    (hV r).mono fun x hx =>
      congrArg (fun z => β i t x • radialDetector (h^(-1/16 : ℝ)) z) hx
  have hJ (j : Fin (n+2)) :
      (fun x => β i t x • fderiv ℝ (radialDetector (h^(-1/16 : ℝ))) (F x) (D x j)+
          ⟪dβ i t x,EuclideanSpace.basisFun (Fin (n+2)) ℝ j⟫_ℝ • radialDetector (h^(-1/16 : ℝ)) (F x)) =ᵐ[round n]
        fun x => weakClippedDerivative J β dβ h i t x j := by
    filter_upwards [hV 0,hD j] with x hx hy
    rw [hx,hy]
    rfl
  obtain ⟨hY₂,hJ₂,U₀,hU,hM,hE⟩ := hj
  refine ⟨hY₂.ae_eq hY,fun j => (hJ₂ j).ae_eq (hJ j),U₀,hU,?_,?_⟩
  · exact hM.congr fun k => integral_congr_ae (hY.mono fun x hx => congrArg (fun w => ‖U₀ k x-w‖^2) hx)
  · exact fun j => (hE j).congr fun k => integral_congr_ae
      ((hJ j).mono fun x hx => congrArg
        (fun w => ‖fderiv ℝ (U₀ k) x (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ j))-w‖^2) hx)

end RecoveryGradientList

end YauGap.Recovery
