module

public import Gap.Paper.FixedRankDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- Smooth function representing the localized value and first jet
tested against the corresponding jet of another smooth field. -/
def fixedRankJetTest (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) (x : Amb n) : FixedRank n rank :=
  -((1/(2*(n : ℝ))) • ∑ p : RotationPlanes n, fixedRankLieDerivative (coordinateKilling p)
    (fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y) x) +
    (t⁻¹ * (χ x)^2) • U x

theorem fixedRankJetTest_smooth (t : ℝ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {U : Amb n → FixedRank n rank} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (fixedRankJetTest t χ U) := by
  unfold fixedRankJetTest
  exact ((ContDiff.sum fun p _ => fixedRankLieDerivative_contDiff _
    ((hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU))).const_smul _).neg.add
    ((contDiff_const.mul (hχ.pow 2)).smul hU)

theorem fixedRankJetTest_zero_of_eventually_zero (t : ℝ) {χ : Amb n → ℝ}
    {U : Amb n → FixedRank n rank} {x : Amb n} (hχ : χ =ᶠ[𝓝 x] 0) :
    fixedRankJetTest t χ U x = 0 := by
  have hx : χ x = 0 := hχ.eq_of_nhds
  have hZero (p : RotationPlanes n) :
      (fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hχ] with y hy
    change (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y = 0
    simp [hy]
  have hV (p : RotationPlanes n) : fixedRankLieDerivative (coordinateKilling p)
      (fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y) x = 0 := by
    let P (y:Amb n):=(χ y)^2•fixedRankLieDerivative (coordinateKilling p) U y
    let G:End n→Amb n:=fun A=>A x
    have hG:ContinuousAt G 1:=(ContinuousLinearMap.apply ℝ (Amb n) x).continuous.continuousAt
    have hZeroA: (fun A:End n=>fixedRankPullback A (P (A x)))=ᶠ[𝓝 1] 0:=by
      have hT:Tendsto G (𝓝 1) (𝓝 x):=show Tendsto G (𝓝 1) (𝓝 (G 1)) from hG
      filter_upwards [hT.eventually (hZero p)] with A hA
      change fixedRankPullback A (P (A x))=0
      change P (A x)=0 at hA
      rw [hA,map_zero]
    change fderiv ℝ (fun A:End n=>fixedRankPullback A (P (A x))) 1 (coordinateKilling p)=0
    have hF:fderiv ℝ (fun A:End n=>fixedRankPullback A (P (A x))) 1=fderiv ℝ (0:End n→FixedRank n rank) 1:=hZeroA.fderiv_eq
    rw [hF]
    change fderiv ℝ (fun _:End n=>(0:FixedRank n rank)) 1 (coordinateKilling p)=0
    rw [fderiv_const_apply];rfl
  simp only [fixedRankJetTest,hV,hx,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,smul_zero,
    neg_zero,zero_smul,add_zero]

theorem fixedRankJetTest_pair (hn : 0 < n) (t : ℝ)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → FixedRank n rank}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundFixedRankPair n (fixedRankJetTest t χ U) V =
      (∫ x,(χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ ∂round n) +
      t⁻¹*(∫ x,(χ x)^2*⟪U x,V x⟫_ℝ ∂round n) := by
  let b := 1/(2*(n : ℝ))
  let P (p : RotationPlanes n) := fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y
  let R (p : RotationPlanes n) x :=
    ⟪fixedRankLieDerivative (coordinateKilling p) (P p) x,V x⟫_ℝ
  let S (p : RotationPlanes n) x :=
    (χ x)^2*⟪fixedRankLieDerivative (coordinateKilling p) U x,
      fixedRankLieDerivative (coordinateKilling p) V x⟫_ℝ
  have hR (p : RotationPlanes n) : Integrable (R p) (round n) :=
    (Smoothing.round_param n).integrable
      ((fixedRankLieDerivative_contDiff _ ((hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU))).continuous.inner
        hV.continuous)
  have hS (p : RotationPlanes n) : Integrable (S p) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((fixedRankLieDerivative_contDiff (coordinateKilling p) hU).continuous.inner
        (fixedRankLieDerivative_contDiff (coordinateKilling p) hV).continuous))
  have hCalc (p : RotationPlanes n) : (∫ x,R p x ∂round n) = -(∫ x,S p x ∂round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have hp : ContDiff ℝ ∞ (P p) := (hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU)
    have h := round_fixedRank_lie_green hn (e p.1) (e p.2) hp hV
    change (∫ x,R p x ∂round n) =
      -(∫ x,⟪P p x,fixedRankLieDerivative (coordinateKilling p) V x⟫_ℝ ∂round n) at h
    simpa only [P,real_inner_smul_left,S,smul_eq_mul] using h
  have hM : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  have hI : Integrable (fun x => -b*(∑ p : RotationPlanes n,R p x)) (round n) :=
    (integrable_finsetSum _ (fun p _ => hR p)).const_mul (-b)
  change (∫ x,⟪-(b • ∑ p : RotationPlanes n,fixedRankLieDerivative (coordinateKilling p) (P p) x)+
    (t⁻¹*(χ x)^2) • U x,V x⟫_ℝ ∂round n) = _
  simp only [inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
  have hEq (x : Amb n) : (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ =
      b*∑ p : RotationPlanes n,S p x := by
    rw [fixedRankJet_inner]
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
