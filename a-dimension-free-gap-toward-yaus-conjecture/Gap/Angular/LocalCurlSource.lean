module

public import Gap.Angular.LocalCaccioppoli
public import Gap.Angular.TensorBochner
public import Gap.Geometry.TensorRoughLaplacian

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

private theorem clm_add_app {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S T : E →L[ℝ] F) (x : E) :
    (S+T) x = S x+T x := rfl

private theorem clm_smul_app {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (T : E →L[ℝ] F) (x : E) :
    (a • T) x = a • T x := rfl

/-- Curl with the order of slots in the paper. -/
noncomputable def roundTensorCurl (T : Amb n → End n) (x u v w : Amb n) : ℝ :=
  ⟪v,covDTensor T x u w⟫_ℝ-⟪u,covDTensor T x v w⟫_ℝ

noncomputable def wedgeTensor (d : Amb n) (T : End n) (u v w : Amb n) : ℝ :=
  ⟪d,u⟫_ℝ*⟪v,T w⟫_ℝ-⟪d,v⟫_ℝ*⟪u,T w⟫_ℝ

theorem covDTensor_product_rule (_hn : 0 < n) {f : Amb n → ℝ} {T : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T)
    {x : Amb n} (_hx : ‖x‖ = Real.sqrt n)
    (hTan : T x x = 0 ∧ ∀ w, ⟪T x w,x⟫_ℝ = 0) (u : Amb n) :
    covDTensor (fun y ↦ f y • T y) x u =
      f x • covDTensor T x u + ⟪gradS f x,u⟫_ℝ • T x := by
  have hRP (w : Amb n) : T x (proj x w) = T x w := by
    rw [proj_apply,map_sub,map_smul,map_smul,hTan.1,smul_zero,smul_zero,sub_zero]
  have hLP (w : Amb n) : proj x (T x w) = T x w := by
    rw [proj_apply,real_inner_comm _ _,hTan.2 w,zero_smul,smul_zero,sub_zero]
  have hDF : fderiv ℝ f x (proj x u) = ⟪gradS f x,u⟫_ℝ := by
    rw [gradS,proj_inner_swap]
    have hg := HasGradientAt.hasFDerivAt (DifferentiableAt.hasGradientAt (hf.differentiable (by simp) x))
    rw [hg.fderiv]
    rfl
  unfold covDTensor
  rw [fderiv_fun_smul (hf.differentiable (by simp) x) (hT.differentiable (by simp) x)]
  ext1 w
  simp only [ContinuousLinearMap.comp_apply,clm_add_app,clm_smul_app,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,hDF,hRP,hLP]

theorem roundTensorCurl_product_rule (hn : 0 < n) {f : Amb n → ℝ} {T : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hTan : T x x = 0 ∧ ∀ w, ⟪T x w,x⟫_ℝ = 0) (u v w : Amb n) :
    roundTensorCurl (fun y ↦ f y • T y) x u v w =
      f x*roundTensorCurl T x u v w + wedgeTensor (gradS f x) (T x) u v w := by
  unfold roundTensorCurl wedgeTensor
  simp only [covDTensor_product_rule hn hf hT hx hTan,clm_add_app,
    clm_smul_app,inner_add_right,real_inner_smul_right]
  ring

theorem roundTensorCurl_add {T V : Amb n → End n} (hT : ContDiff ℝ ∞ T) (hV : ContDiff ℝ ∞ V)
    (x u v w : Amb n) :
    roundTensorCurl (T+V) x u v w = roundTensorCurl T x u v w + roundTensorCurl V x u v w := by
  unfold roundTensorCurl
  simp only [covDTensor_add_field hT hV,clm_add_app,inner_add_right]
  ring

theorem roundTensorCurl_const_smul (s : ℝ) (T : Amb n → End n) (x u v w : Amb n) :
    roundTensorCurl (s • T) x u v w = s*roundTensorCurl T x u v w := by
  unfold roundTensorCurl
  simp only [covDTensor_smul_field,clm_smul_app,real_inner_smul_right,mul_sub]

theorem wedgeTensor_add (d : Amb n) (T V : End n) (u v w : Amb n) :
    wedgeTensor d (T+V) u v w = wedgeTensor d T u v w + wedgeTensor d V u v w := by
  unfold wedgeTensor
  simp only [clm_add_app,inner_add_right]
  ring

theorem wedgeTensor_smul (d : Amb n) (s : ℝ) (T : End n) (u v w : Amb n) :
    wedgeTensor d (s • T) u v w = s*wedgeTensor d T u v w := by
  unfold wedgeTensor
  simp only [clm_smul_app,real_inner_smul_right]
  ring

/-- Multiplying by a rank-one component in the covector slot contributes
zero. This is the pointwise cancellation used before averaging the normals. -/
theorem wedgeTensor_line_annihilation (d ν u v w : Amb n) :
    wedgeTensor ((rankOne ℝ ν ν) d) (rankOne ℝ ν ν) u v w = 0 := by
  unfold wedgeTensor
  simp only [rankOne_apply,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm u ν,real_inner_comm v ν]
  ring

/-- The actual curl identity underlying (W:14), before expanding the
complementary tensor as its sampled normal second moment. -/
theorem round_curl_corrected_product (hn : 0 < n) {ξ y : Amb n → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hy : ContDiff ℝ ∞ y)
    {P : Amb n → End n} (hP : ContDiff ℝ ∞ P)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hTan : P x x = 0 ∧ ∀ w, ⟪P x w,x⟫_ℝ = 0)
    {s : ℝ} (u v w : Amb n) :
    let Z := s • hessS y + P
    roundTensorCurl (fun a ↦ ξ a • P a) x u v w =
      roundTensorCurl (fun a ↦ ξ a • Z a) x u v w -
        wedgeTensor (gradS ξ x) (Z x) u v w +
        wedgeTensor (gradS ξ x) (P x) u v w -
        s*ξ x*roundTensorCurl (hessS y) x u v w := by
  let Z := s • hessS y + P
  have hH : ContDiff ℝ ∞ (hessS y) := contDiff_covD (contDiff_gradS hy)
  have hHT : hessS y x x = 0 ∧ ∀ a, ⟪hessS y x a,x⟫_ℝ = 0 := by
    constructor
    · change proj x (fderiv ℝ (gradS y) x (proj x x)) = 0
      rw [proj_position_zero hn hx,map_zero,map_zero]
    · exact fun _ ↦ proj_tangent hn hx _
  have hZT : Z x x = 0 ∧ ∀ a, ⟪Z x a,x⟫_ℝ = 0 := by
    simp [Z,Pi.add_apply,Pi.smul_apply,hHT.1,hTan.1,smul_zero,inner_add_left,
      real_inner_smul_left,hHT.2,hTan.2,mul_zero]
  change roundTensorCurl (fun a ↦ ξ a • P a) x u v w =
    roundTensorCurl (fun a ↦ ξ a • Z a) x u v w -
      wedgeTensor (gradS ξ x) (Z x) u v w + wedgeTensor (gradS ξ x) (P x) u v w -
      s*ξ x*roundTensorCurl (hessS y) x u v w
  rw [roundTensorCurl_product_rule hn hξ hP hx hTan,
    roundTensorCurl_product_rule hn hξ (show ContDiff ℝ ∞ Z from (hH.const_smul s).add hP) hx hZT]
  unfold Z
  rw [roundTensorCurl_add (T := s • hessS y) (hH.const_smul s) hP,roundTensorCurl_const_smul]
  ring

end YauGap.Geometry
