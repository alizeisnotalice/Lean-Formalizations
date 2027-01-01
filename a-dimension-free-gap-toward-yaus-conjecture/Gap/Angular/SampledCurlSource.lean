module

public import Gap.Angular.LocalCurlSource
public import Gap.Angular.CorrectedChargePairings
public import Gap.Geometry.TensorRoughMetric

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem wedgeTensor_sampled_complement {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ν : κ → Amb n) (d u v w : Amb n) :
    let J k := rankOne ℝ (ν k) (ν k)
    (∑ k, p k*wedgeTensor (d-J k d) (J k) u v w) =
      wedgeTensor d (∑ k, p k • J k) u v w := by
  let J k := rankOne ℝ (ν k) (ν k)
  have he (k : κ) : wedgeTensor (d-J k d) (J k) u v w = wedgeTensor d (J k) u v w := by
    have ha := wedgeTensor_line_annihilation d (ν k) u v w
    change wedgeTensor (J k d) (J k) u v w = 0 at ha
    unfold wedgeTensor at *
    rw [inner_sub_left,inner_sub_left]
    linarith only [ha]
  change (∑ k, p k*wedgeTensor (d-J k d) (J k) u v w) =
    wedgeTensor d (∑ k, p k • J k) u v w
  simp_rw [he]
  simp only [wedgeTensor,_root_.sum_apply, inner_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change p k*(⟪d,u⟫_ℝ*⟪v,J k w⟫_ℝ-⟪d,v⟫_ℝ*⟪u,J k w⟫_ℝ) =
    ⟪d,u⟫_ℝ*⟪v,p k • J k w⟫_ℝ-⟪d,v⟫_ℝ*⟪u,p k • J k w⟫_ℝ
  simp only [real_inner_smul_right]
  ring

theorem normalChargeTensor_smooth (h : SmoothPair ρ A) {q : Amb n → ℝ}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (normalChargeTensor ρ A q) :=
  (h.1.mul hq).smul (contDiff_proj.sub h.2.1)

theorem normalChargeTensor_tangent (hn : 0 < n) (h : SmoothPair ρ A) (q : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    normalChargeTensor ρ A q x x = 0 ∧ ∀ v, ⟪normalChargeTensor ρ A q x v,x⟫_ℝ = 0 := by
  have hA := (h.2.2.2 x hx).2.1
  constructor
  · change (ρ x*q x) • (proj x x-A x x) = 0
    rw [proj_position_zero hn hx,hA.1,sub_self,smul_zero]
  · intro v
    change ⟪(ρ x*q x) • (proj x v-A x v),x⟫_ℝ = 0
    rw [real_inner_smul_left,inner_sub_left,proj_tangent hn hx,hA.2.1 v x,hA.1,inner_zero_right,
      sub_self,mul_zero]

/-- The product decomposition (W:14) on the physical sphere, including
the exact cancellation in each sampled rank-one normal tensor. -/
theorem round_sampled_local_curl (hn : 0 < n) (h : SmoothPair ρ A)
    {W q ξ y : Amb n → ℝ}
    (hW : ContDiff ℝ ∞ W) (hq : ContDiff ℝ ∞ q) (hξ : ContDiff ℝ ∞ ξ) (hy : ContDiff ℝ ∞ y)
    (hRatio : ∀ x, ‖x‖ = Real.sqrt n → W x = ξ x*q x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {κ : Type*} [Fintype κ] (p : κ → ℝ) (ν : κ → Amb n)
    (hB : (∑ k, p k • rankOne ℝ (ν k) (ν k)) = complement A x)
    {s : ℝ} (u v w : Amb n) :
    let Z := correctedTensor ρ A s y q
    let d := gradS W x - ξ x • gradS q x
    let J k := rankOne ℝ (ν k) (ν k)
    roundTensorCurl (normalChargeTensor ρ A W) x u v w =
      roundTensorCurl (fun a ↦ ξ a • Z a) x u v w -
        wedgeTensor (gradS ξ x) (Z x) u v w +
        ρ x*(∑ k, p k*wedgeTensor (d-J k d) (J k) u v w) -
        s*ξ x*roundTensorCurl (hessS y) x u v w := by
  let P := normalChargeTensor ρ A q
  let Z := s • hessS y + P
  let J k := rankOne ℝ (ν k) (ν k)
  let d := gradS W x - ξ x • gradS q x
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hq
  have hEq : ∀ a, ‖a‖ = Real.sqrt n → normalChargeTensor ρ A W a = ξ a • P a := by
    intro a ha
    change (ρ a*W a) • complement A a = ξ a • ((ρ a*q a) • complement A a)
    rw [hRatio a ha,smul_smul]
    congr 1
    ring
  have hCurl : roundTensorCurl (normalChargeTensor ρ A W) x u v w =
      roundTensorCurl (fun a ↦ ξ a • P a) x u v w := by
    unfold roundTensorCurl
    rw [covDTensor_eqOn_round hn (normalChargeTensor_smooth h hW) (hξ.smul hP) hEq hx,
      covDTensor_eqOn_round hn (normalChargeTensor_smooth h hW) (hξ.smul hP) hEq hx]
    rfl
  have hGrad : d = q x • gradS ξ x := by
    have he : gradS W x = gradS (ξ*q) x :=
      gradS_eqOn_round hn hW (hξ.mul hq) hRatio hx
    unfold d
    rw [he,gradS_product_apply hξ hq]
    abel
  have hSample := wedgeTensor_sampled_complement p ν d u v w
  change (∑ k, p k*wedgeTensor (d-J k d) (J k) u v w) =
    wedgeTensor d (∑ k, p k • J k) u v w at hSample
  change roundTensorCurl (normalChargeTensor ρ A W) x u v w =
    roundTensorCurl (fun a ↦ ξ a • Z a) x u v w -
      wedgeTensor (gradS ξ x) (Z x) u v w +
      ρ x*(∑ k, p k*wedgeTensor (d-J k d) (J k) u v w) -
      s*ξ x*roundTensorCurl (hessS y) x u v w
  rw [hCurl,round_curl_corrected_product hn hξ hy hP hx (normalChargeTensor_tangent hn h q hx),
    hSample,hB,hGrad]
  have hIdentity : wedgeTensor (gradS ξ x) (P x) u v w =
      ρ x*wedgeTensor (q x • gradS ξ x) (complement A x) u v w := by
    unfold P normalChargeTensor wedgeTensor
    simp [real_inner_smul_left,real_inner_smul_right]
    ring
  rw [hIdentity]

end YauGap.Geometry
