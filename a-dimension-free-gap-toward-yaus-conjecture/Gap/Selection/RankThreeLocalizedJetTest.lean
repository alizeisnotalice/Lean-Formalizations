module

public import Gap.Selection.RankThreeDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- Smooth function representing the localized value and first jet
tested against the corresponding jet of another smooth field. -/
def rankThreeJetTest (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  -((1/(2*(n : ℝ))) • ∑ p : RotationPlanes n, rankThreeLieDerivative (coordinateKilling p)
    (fun y => (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y) x) +
    (t⁻¹ * (χ x)^2) • U x

theorem rankThreeJetTest_smooth (t : ℝ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (rankThreeJetTest t χ U) := by
  unfold rankThreeJetTest
  exact ((ContDiff.sum fun p _ => rankThreeLieDerivative_contDiff _
    ((hχ.pow 2).smul (rankThreeLieDerivative_contDiff _ hU))).const_smul _).neg.add
    ((contDiff_const.mul (hχ.pow 2)).smul hU)

theorem rankThreeJetTest_zero_of_eventually_zero (t : ℝ) {χ : Amb n → ℝ}
    {U : Amb n → RankThree n} {x : Amb n} (hχ : χ =ᶠ[𝓝 x] 0) :
    rankThreeJetTest t χ U x = 0 := by
  have hx : χ x = 0 := hχ.eq_of_nhds
  have hZero (p : RotationPlanes n) :
      (fun y => (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hχ] with y hy
    change (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y = 0
    simp [hy]
  have hV (p : RotationPlanes n) : rankThreeLieDerivative (coordinateKilling p)
      (fun y => (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y) x = 0 := by
    let P (y : Amb n) := (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y
    have hD : fderiv ℝ P x = fderiv ℝ (0 : Amb n → RankThree n) x := (hZero p).fderiv_eq
    have hP : P x = 0 := (hZero p).eq_of_nhds
    change fderiv ℝ P x (coordinateKilling p x) + rankThreeSlot (coordinateKilling p) (P x) = 0
    rw [hD,hP]
    change (fderiv ℝ (fun _ : Amb n => (0 : RankThree n)) x) (coordinateKilling p x) +
      rankThreeSlot (coordinateKilling p) 0 = _
    rw [fderiv_const_apply]
    have h := (rankThreeSlotCLM (coordinateKilling p)).map_zero
    change rankThreeSlot (coordinateKilling p) 0 = 0 at h
    simp [h]
  simp only [rankThreeJetTest,hV,hx,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,smul_zero,
    neg_zero,zero_smul,add_zero]

theorem rankThreeJetTest_pair (hn : 0 < n) (t : ℝ)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → RankThree n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundRankThreePair n (rankThreeJetTest t χ U) V =
      (∫ x,(χ x)^2*⟪rankThreeJet U x,rankThreeJet V x⟫_ℝ ∂round n) +
      t⁻¹*(∫ x,(χ x)^2*⟪U x,V x⟫_ℝ ∂round n) := by
  let b := 1/(2*(n : ℝ))
  let P (p : RotationPlanes n) := fun y => (χ y)^2 • rankThreeLieDerivative (coordinateKilling p) U y
  let R (p : RotationPlanes n) x :=
    ⟪rankThreeLieDerivative (coordinateKilling p) (P p) x,V x⟫_ℝ
  let S (p : RotationPlanes n) x :=
    (χ x)^2*⟪rankThreeLieDerivative (coordinateKilling p) U x,
      rankThreeLieDerivative (coordinateKilling p) V x⟫_ℝ
  have hR (p : RotationPlanes n) : Integrable (R p) (round n) :=
    (Smoothing.round_param n).integrable
      ((rankThreeLieDerivative_contDiff _ ((hχ.pow 2).smul (rankThreeLieDerivative_contDiff _ hU))).continuous.inner
        hV.continuous)
  have hS (p : RotationPlanes n) : Integrable (S p) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((rankThreeLieDerivative_contDiff (coordinateKilling p) hU).continuous.inner
        (rankThreeLieDerivative_contDiff (coordinateKilling p) hV).continuous))
  have hCalc (p : RotationPlanes n) : (∫ x,R p x ∂round n) = -(∫ x,S p x ∂round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have hp : ContDiff ℝ ∞ (P p) := (hχ.pow 2).smul (rankThreeLieDerivative_contDiff _ hU)
    have h := round_rankThree_lie_green hn (e p.1) (e p.2) hp hV
    change (∫ x,R p x ∂round n) =
      -(∫ x,⟪P p x,rankThreeLieDerivative (coordinateKilling p) V x⟫_ℝ ∂round n) at h
    simpa only [P,real_inner_smul_left,S,smul_eq_mul] using h
  have hM : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  have hI : Integrable (fun x => -b*(∑ p : RotationPlanes n,R p x)) (round n) :=
    (integrable_finsetSum _ (fun p _ => hR p)).const_mul (-b)
  change (∫ x,⟪-(b • ∑ p : RotationPlanes n,rankThreeLieDerivative (coordinateKilling p) (P p) x)+
    (t⁻¹*(χ x)^2) • U x,V x⟫_ℝ ∂round n) = _
  simp only [inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
  have hEq (x : Amb n) : (χ x)^2*⟪rankThreeJet U x,rankThreeJet V x⟫_ℝ =
      b*∑ p : RotationPlanes n,S p x := by
    rw [rankThreeJet_inner]
    unfold S b
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLin (x : Amb n) :
      -(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪U x,V x⟫_ℝ =
        -b*(∑ p : RotationPlanes n,R p x)+t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by ring
  change (∫ x,-(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪U x,V x⟫_ℝ ∂round n) = _
  simp_rw [hLin]
  simp_rw [hEq]
  rw [integral_add hI (hM.const_mul t⁻¹),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun p _ => hR p),integral_finsetSum Finset.univ (fun p _ => hS p)]
  simp only [hCalc,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg]

end YauGap.Selection
