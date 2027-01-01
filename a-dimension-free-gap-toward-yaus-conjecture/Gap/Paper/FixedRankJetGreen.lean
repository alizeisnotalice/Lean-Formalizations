module

public import Gap.Paper.FixedRankJet
public import Gap.Paper.FixedRankSlotOperator

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2000000

def fixedRankHeatD (V : Amb n → FixedRank n k) : Amb n → FixedRank n k := fun x => -fixedRankCasimir V x

theorem fixedRankJet_inner (V W : Amb n → FixedRank n k) (x : Amb n) :
    ⟪fixedRankJet V x,fixedRankJet W x⟫_ℝ = (1/(2*(n : ℝ)))*∑ p : RotationPlanes n,
      ⟪fixedRankLieDerivative (coordinateKilling p) V x,
        fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ⟪Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) V x,
    Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]

theorem round_fixedRankJet_green (hn : 0 < n) {V W : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x,⟪fixedRankHeatD V x,W x⟫_ℝ ∂round n) =
      ∫ x,⟪fixedRankJet V x,fixedRankJet W x⟫_ℝ ∂round n := by
  let F (p : RotationPlanes n) x :=
    ⟪fixedRankLieDerivative (coordinateKilling p) V x,fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ
  have hI (p : RotationPlanes n) : Integrable (F p) (round n) :=
    (Smoothing.round_param n).integrable
      ((fixedRankLieDerivative_contDiff (coordinateKilling p) hV).continuous.inner
        (fixedRankLieDerivative_contDiff (coordinateKilling p) hW).continuous)
  simp_rw [fixedRankJet_inner]
  change _ = ∫ x,(1/(2*(n : ℝ)))*∑ p : RotationPlanes n,F p x ∂round n
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun p _ => hI p),Fintype.sum_prod_type]
  unfold fixedRankHeatD
  simp only [inner_neg_left,integral_neg]
  change -roundFixedRankPair n (fixedRankCasimir V) W = _
  rw [round_fixedRank_casimir_pair hn hV hW,neg_neg]
  rfl

theorem fixedRankLieDerivative_scalar_mul (K : End n) {f : Amb n → ℝ} {V : Amb n → FixedRank n k}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankLieDerivative K (fun y => f y • V y) x =
      fderiv ℝ f x (K x) • V x + f x • fixedRankLieDerivative K V x := by
  have hd : fderiv ℝ (fun y => f y • V y) x =
      f x • fderiv ℝ V x + (fderiv ℝ f x).smulRight (V x) :=
    fderiv_smul (hf.differentiable (by simp) x) (hV.differentiable (by simp) x)
  have hF:ContDiff ℝ ∞ (fun y=>f y•V y):=hf.smul hV
  rw [fixedRankLieDerivative_decompose K hF x,fixedRankLieDerivative_decompose K hV x]
  let J := fixedRankSlotCLM (k:=k) K
  change fderiv ℝ (fun y => f y • V y) x (K x)+J (f x • V x) =
    fderiv ℝ f x (K x) • V x + f x • (fderiv ℝ V x (K x)+J (V x))
  rw [hd,map_smul,smul_add]
  change (f x • fderiv ℝ V x (K x)+fderiv ℝ f x (K x) • V x)+f x • J (V x) = _
  abel

theorem fixedRankJet_exp_mul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {W : Amb n → FixedRank n k} (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankJet (fun y => Real.exp (φ y) • W y) x =
        Real.exp (φ x) • (fixedRankJet W x+fixedRankWeightJet φ (W x) x) := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • fixedRankLieDerivative K (fun y => Real.exp (φ y) • W y) x =
    Real.exp (φ x) • (c • fixedRankLieDerivative K W x+(c*fderiv ℝ φ x (K x)) • W x)
  have hE : ContDiff ℝ ∞ (fun y => Real.exp (φ y)) := Real.contDiff_exp.comp hφ
  have hD : fderiv ℝ (fun y => Real.exp (φ y)) x (K x) =
      Real.exp (φ x)*fderiv ℝ φ x (K x) := by
    rw [fderiv_exp (hφ.differentiable (by simp) x)]
    rfl
  rw [fixedRankLieDerivative_scalar_mul K hE hW,hD]
  simp only [smul_add,smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem fixedRankWeightJet_two_smul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (T : FixedRank n k) (x : Amb n) :
    fixedRankWeightJet (fun y => 2*φ y) T x = (2:ℝ) • fixedRankWeightJet φ T x := by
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
