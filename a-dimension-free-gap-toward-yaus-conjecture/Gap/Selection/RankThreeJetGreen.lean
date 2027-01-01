module

public import Gap.Selection.RankThreeJet
public import Gap.Geometry.RankThreeLieGreen

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeHeatD (V : Amb n → RankThree n) : Amb n → RankThree n := fun x => -rankThreeCasimir V x

theorem rankThreeJet_inner (V W : Amb n → RankThree n) (x : Amb n) :
    ⟪rankThreeJet V x,rankThreeJet W x⟫_ℝ = (1/(2*(n : ℝ)))*∑ p : RotationPlanes n,
      ⟪rankThreeLieDerivative (coordinateKilling p) V x,
        rankThreeLieDerivative (coordinateKilling p) W x⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ⟪Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) V x,
    Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) W x⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]

theorem round_rankThreeJet_green (hn : 0 < n) {V W : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x,⟪rankThreeHeatD V x,W x⟫_ℝ ∂round n) =
      ∫ x,⟪rankThreeJet V x,rankThreeJet W x⟫_ℝ ∂round n := by
  let F (p : RotationPlanes n) x :=
    ⟪rankThreeLieDerivative (coordinateKilling p) V x,rankThreeLieDerivative (coordinateKilling p) W x⟫_ℝ
  have hI (p : RotationPlanes n) : Integrable (F p) (round n) :=
    (Smoothing.round_param n).integrable
      ((rankThreeLieDerivative_contDiff (coordinateKilling p) hV).continuous.inner
        (rankThreeLieDerivative_contDiff (coordinateKilling p) hW).continuous)
  simp_rw [rankThreeJet_inner]
  change _ = ∫ x,(1/(2*(n : ℝ)))*∑ p : RotationPlanes n,F p x ∂round n
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun p _ => hI p),Fintype.sum_prod_type]
  unfold rankThreeHeatD
  simp only [inner_neg_left,integral_neg]
  change -roundRankThreePair n (rankThreeCasimir V) W = _
  rw [round_rankThree_casimir_pair hn hV hW,neg_neg]
  rfl

theorem rankThreeLieDerivative_scalar_mul (K : End n) {f : Amb n → ℝ} {V : Amb n → RankThree n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeLieDerivative K (fun y => f y • V y) x =
      fderiv ℝ f x (K x) • V x + f x • rankThreeLieDerivative K V x := by
  have hd : fderiv ℝ (fun y => f y • V y) x =
      f x • fderiv ℝ V x + (fderiv ℝ f x).smulRight (V x) :=
    fderiv_smul (hf.differentiable (by simp) x) (hV.differentiable (by simp) x)
  let J := rankThreeSlotCLM K
  change fderiv ℝ (fun y => f y • V y) x (K x)+J (f x • V x) =
    fderiv ℝ f x (K x) • V x + f x • (fderiv ℝ V x (K x)+J (V x))
  rw [hd,map_smul,smul_add]
  change (f x • fderiv ℝ V x (K x)+fderiv ℝ f x (K x) • V x)+f x • J (V x) = _
  abel

theorem rankThreeJet_exp_mul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {W : Amb n → RankThree n} (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    rankThreeJet (fun y => Real.exp (φ y) • W y) x =
        Real.exp (φ x) • (rankThreeJet W x+rankThreeWeightJet φ (W x) x) := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • rankThreeLieDerivative K (fun y => Real.exp (φ y) • W y) x =
    Real.exp (φ x) • (c • rankThreeLieDerivative K W x+(c*fderiv ℝ φ x (K x)) • W x)
  have hE : ContDiff ℝ ∞ (fun y => Real.exp (φ y)) := Real.contDiff_exp.comp hφ
  have hD : fderiv ℝ (fun y => Real.exp (φ y)) x (K x) =
      Real.exp (φ x)*fderiv ℝ φ x (K x) := by
    rw [fderiv_exp (hφ.differentiable (by simp) x)]
    rfl
  rw [rankThreeLieDerivative_scalar_mul K hE hW,hD]
  simp only [smul_add,smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem rankThreeWeightJet_two_smul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (T : RankThree n) (x : Amb n) :
    rankThreeWeightJet (fun y => 2*φ y) T x = (2:ℝ) • rankThreeWeightJet φ T x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change (c*fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x)) • T =
    (2:ℝ) • ((c*fderiv ℝ φ x (coordinateKilling p x)) • T)
  have hD : fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x) =
      2*fderiv ℝ φ x (coordinateKilling p x) := by
    rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
    rfl
  rw [hD,smul_smul]
  congr 1
  ring

end YauGap.Selection
