module

public import Gap.Selection.RotationTensorDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates

private theorem tensorCoords_continuous (V : Amb n → End n) (hV : Continuous V) :
    Continuous (fun x => tc (V x)) :=
  Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hV

/-- Smooth function representing the localized value and first jet
tested against the corresponding jet of another smooth field. -/
def tensorJetTest (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) (x : Amb n) : End n :=
  -((1/(2*(n : ℝ))) • ∑ p : RotationPlanes n, tensorLieDerivative (coordinateKilling p)
    (fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y) x) +
    (t⁻¹ * (χ x)^2) • U x

theorem tensorJetTest_smooth (t : ℝ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (tensorJetTest t χ U) := by
  unfold tensorJetTest
  exact ((ContDiff.sum fun p _ => tensorLieDerivative_contDiff _
    ((hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU))).const_smul _).neg.add
    ((contDiff_const.mul (hχ.pow 2)).smul hU)

theorem tensorJetTest_zero_of_eventually_zero (t : ℝ) {χ : Amb n → ℝ}
    {U : Amb n → End n} {x : Amb n} (hχ : χ =ᶠ[𝓝 x] 0) :
    tensorJetTest t χ U x = 0 := by
  have hx : χ x = 0 := hχ.eq_of_nhds
  have hZero (p : RotationPlanes n) :
      (fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hχ] with y hy
    change (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y = 0
    rw [show χ y = 0 from hy,zero_pow two_ne_zero]
    exact zero_smul ℝ (tensorLieDerivative (coordinateKilling p) U y)
  have hV (p : RotationPlanes n) : tensorLieDerivative (coordinateKilling p)
      (fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y) x = 0 := by
    let P (y : Amb n) := (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y
    have hD : fderiv ℝ P x = fderiv ℝ (0 : Amb n → End n) x := (hZero p).fderiv_eq
    have hP : P x = 0 := (hZero p).eq_of_nhds
    unfold tensorLieDerivative
    change fderiv ℝ P x (coordinateKilling p x) + P x * coordinateKilling p -
      coordinateKilling p * P x = _
    rw [hD,hP]
    change (fderiv ℝ (fun _ : Amb n => (0 : End n)) x) (coordinateKilling p x) + 0 * _ - _ * 0 = _
    simp only [fderiv_const_apply,zero_mul,mul_zero,add_zero,sub_zero]
    rfl
  simp only [tensorJetTest,hV,hx,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,smul_zero,
    neg_zero,zero_add]
  exact zero_smul ℝ (U x)

theorem tensorJetTest_pair (hn : 0 < n) (t : ℝ)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → End n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundTensorPair n (tensorJetTest t χ U) V =
      (∫ x,(χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ ∂round n) +
      t⁻¹*(∫ x,(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ ∂round n) := by
  let b := 1/(2*(n : ℝ))
  let P (p : RotationPlanes n) := fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y
  let R (p : RotationPlanes n) x :=
    ⟪tc (tensorLieDerivative (coordinateKilling p) (P p) x),tc (V x)⟫_ℝ
  let S (p : RotationPlanes n) x :=
    (χ x)^2*⟪tc (tensorLieDerivative (coordinateKilling p) U x),
      tc (tensorLieDerivative (coordinateKilling p) V x)⟫_ℝ
  have hR (p : RotationPlanes n) : Integrable (R p) (round n) :=
    (Smoothing.round_param n).integrable
      ((tensorCoords_continuous _ (tensorLieDerivative_contDiff _ ((hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU))).continuous).inner
        (tensorCoords_continuous _ hV.continuous))
  have hS (p : RotationPlanes n) : Integrable (S p) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((tensorCoords_continuous _ (tensorLieDerivative_contDiff (coordinateKilling p) hU).continuous).inner
        (tensorCoords_continuous _ (tensorLieDerivative_contDiff (coordinateKilling p) hV).continuous)))
  have hCalc (p : RotationPlanes n) : (∫ x,R p x ∂round n) = -(∫ x,S p x ∂round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have hp : ContDiff ℝ ∞ (P p) := (hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU)
    have h := round_tensor_lie_green hn (e p.1) (e p.2) hp hV
    change (∫ x,R p x ∂round n) =
      -(∫ x,⟪tc (P p x),tc (tensorLieDerivative (coordinateKilling p) V x)⟫_ℝ ∂round n) at h
    simpa only [P,map_smul,real_inner_smul_left,S,smul_eq_mul] using h
  have hM : Integrable (fun x => (χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul ((tensorCoords_continuous _ hU.continuous).inner (tensorCoords_continuous _ hV.continuous)))
  have hI : Integrable (fun x => -b*(∑ p : RotationPlanes n,R p x)) (round n) :=
    (integrable_finsetSum _ (fun p _ => hR p)).const_mul (-b)
  change (∫ x,⟪tc (-(b • ∑ p : RotationPlanes n,tensorLieDerivative (coordinateKilling p) (P p) x)+
    (t⁻¹*(χ x)^2) • U x),tc (V x)⟫_ℝ ∂round n) = _
  simp only [map_add,map_neg,map_smul,map_sum,inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
  have hEq (x : Amb n) : (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ =
      b*∑ p : RotationPlanes n,S p x := by
    rw [rotationTensorJet_inner]
    unfold S b
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLin (x : Amb n) :
      -(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ =
        -b*(∑ p : RotationPlanes n,R p x)+t⁻¹*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) := by ring
  change (∫ x,-(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ ∂round n) = _
  simp_rw [hLin]
  simp_rw [hEq]
  rw [integral_add hI (hM.const_mul t⁻¹),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun p _ => hR p),integral_finsetSum Finset.univ (fun p _ => hS p)]
  simp only [hCalc,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg]

end YauGap.Selection
