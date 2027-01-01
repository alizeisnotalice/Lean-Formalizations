module

public import Gap.Recovery.PerturbationWedge
public import Gap.Recovery.AnnulusNormalSource
public import Gap.Angular.SampledCurlSource
public import Gap.Geometry.RankThreeCurlNorm
public import Gap.Geometry.RankThreeLieAverage
public import Gap.Core.Smoothing.Cone
public import Gap.Angular.ClippingQuadratic

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The extra three-tensor in the curl after the positive scalar charge
multiplier is the actual sampled normal wedge of the perturbation gradient. -/
theorem actual_perturbed_curl_product (hn : 0 < n)
    {ρ V U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (κ : ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let a := fun y => 1+κ*U y
    let K := fun y => a y*V y
    roundCurlRankThree (normalChargeTensor ρ A K) x =
      a x • roundCurlRankThree (normalChargeTensor ρ A V) x +
        (ρ x*κ*V x) • wedgeRankThree (gradS U x) (complement A x) := by
  let a := fun y => 1+κ*U y
  let K := fun y => a y*V y
  let T := normalChargeTensor ρ A V
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hT := normalChargeTensor_smooth h hV
  have hEq : normalChargeTensor ρ A K = fun y => a y • T y := by
    funext y
    change (ρ y*(a y*V y)) • complement A y = a y • ((ρ y*V y) • complement A y)
    rw [smul_smul]
    congr 1
    ring
  have hgrad : gradS a x = κ • gradS U x := by
    let c : Amb n → ℝ := fun _ => 1
    have hc : ContDiff ℝ ∞ c := contDiff_const
    have hκ : ContDiff ℝ ∞ (κ • U) := hU.const_smul κ
    change gradS (c+κ • U) x = _
    rw [Moving.gradS_add hc hκ,Pi.add_apply,Geometry.gradS_const_smul κ U x]
    simp [c,gradS,gradient]
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply PiLp.ext
  rintro ⟨i,j,k⟩
  rw [← rankThreePair_e _ i j k, ← rankThreePair_e _ i j k]
  change rankThreePair (roundCurlRankThree (normalChargeTensor ρ A K) x) (e i) (e j) (e k) = _
  have hCurl (W : Amb n → End n) : rankThreePair (roundCurlRankThree W x) (e i) (e j) (e k) =
      roundTensorCurl W x (e i) (e j) (e k) := roundCurlRankThree_pair W x (e i) (e j) (e k)
  rw [hEq,rankThreePair_add,rankThreePair_smul,rankThreePair_smul,hCurl,hCurl,
    roundTensorCurl_product_rule hn ha hT hx (normalChargeTensor_tangent hn h V hx),hgrad]
  rw [rankThreePair_e]
  change a x*roundTensorCurl T x (e i) (e j) (e k) +
      wedgeTensor (κ • gradS U x) (T x) (e i) (e j) (e k) = a x*roundTensorCurl T x (e i) (e j) (e k) +
        (ρ x*κ*V x)*wedgeTensor (gradS U x) (complement A x) (e i) (e j) (e k)
  have he : T x = (ρ x*V x) • complement A x := rfl
  rw [he]
  unfold wedgeTensor
  have hSm : ((ρ x*V x) • complement A x) (e k) = (ρ x*V x) • (complement A x (e k)) := rfl
  simp only [hSm,real_inner_smul_left,real_inner_smul_right]
  ring

/-- The actual derivative source splits into the original multiplied
source and the intrinsic derivative of the perturbation. -/
theorem actual_perturbed_current_product
    {ρ V U : Amb n → ℝ} {A : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (κ : ℝ) (x : Amb n) :
    let a := fun y => 1+κ*U y
    let K := fun y => a y*V y
    chargeCurrent ρ A K x = a x • chargeCurrent ρ A V x +
      (ρ x*κ*V x) • A x (gradS U x) := by
  let a := fun y => 1+κ*U y
  let K := fun y => a y*V y
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hgrad : gradS a x = κ • gradS U x := by
    let c : Amb n → ℝ := fun _ => 1
    have hc : ContDiff ℝ ∞ c := contDiff_const
    have hκ : ContDiff ℝ ∞ (κ • U) := hU.const_smul κ
    change gradS (c+κ • U) x = _
    rw [Moving.gradS_add hc hκ,Pi.add_apply,Geometry.gradS_const_smul κ U x]
    simp [c,gradS,gradient]
  change (ρ x) • A x (gradS (a*V) x) = _
  rw [gradS_product_apply ha hV x,hgrad,map_add,map_smul,map_smul,smul_add]
  simp only [chargeCurrent,map_smul,smul_smul]
  change (ρ x*(V x*κ)) • A x (gradS U x) + (ρ x*a x) • A x (gradS V x) =
    (a x*ρ x) • A x (gradS V x) + (ρ x*κ*V x) • A x (gradS U x)
  rw [show ρ x*a x = a x*ρ x by ring, show ρ x*(V x*κ) = ρ x*κ*V x by ring,add_comm]

/-- The intrinsic quadratic form controls the length of the stress image
of a vector. This uses the actual admissible symmetric contraction. -/
theorem actual_stress_image_normSq_le {x d : Amb n} {A : Amb n → End n}
    (hA : Admissible x (A x)) : ‖A x d‖^2 ≤ ⟪A x d,d⟫_ℝ := by
  let q := ⟪A x d,d⟫_ℝ
  let Q := ‖A x d‖
  have hQ : 0 ≤ Q := norm_nonneg _
  have hq : 0 ≤ q := hA.2.2.1 _
  have h₁ : ⟪A x (A x d),A x d⟫_ℝ ≤ Q^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have hOp := (A x).le_opNorm (A x d)
    have hC := mul_le_mul_of_nonneg_right (Smoothing.admissible_norm_le hA) hQ
    rw [one_mul] at hC
    have h := mul_le_mul_of_nonneg_right (hOp.trans hC) hQ
    simpa only [pow_two] using h
  have h₂ := positiveSymmetric_abs_inner_le (A x) hA.2.1 hA.2.2.1 d (A x d)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq hQ] at h₃
  change Q^2 ≤ Real.sqrt q*Q at h₃
  change Q^2 ≤ q
  rcases hQ.eq_or_lt with hQ₀ | hQ₁
  · rw [← hQ₀,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact hq
  have hQ' : Q ≤ Real.sqrt q := le_of_mul_le_mul_right (by simpa only [pow_two] using h₃) hQ₁
  simpa only [Real.sq_sqrt hq] using pow_le_pow_left₀ hQ hQ' 2

end YauGap.Recovery
