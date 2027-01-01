module

public import Gap.Angular.TensorBochner
public import Gap.Geometry.TensorGradientTrace
public import Gap.Geometry.TensorHeatCorrection
public import Gap.Endpoint.TangentMultiplier
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Constant-curvature curl of the spherical Hessian -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem covD_covD_ambient_expansion {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (x u v : Amb n) :
    (fderiv ℝ (covD Y) x u : End n) v =
      proj x (fderiv ℝ Y x ((fderiv ℝ proj x u : End n) v)) +
      proj x ((fderiv ℝ (fderiv ℝ Y) x u : End n) (proj x v)) +
      (fderiv ℝ proj x u : End n) (fderiv ℝ Y x (proj x v)) := by
  let D := fderiv ℝ Y
  have hD := (hY.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).differentiable (by simp) x
  have hP := contDiff_proj.differentiable (by simp) x
  have hCov : covD Y = fun y => (proj y).comp ((D y).comp (proj y)) := rfl
  rw [hCov,fderiv_clm_comp hP (hD.clm_comp hP)]
  have he := fderiv_clm_comp hD hP
  change
    proj x ((fderiv ℝ (fun y => (D y).comp (proj y)) x u : End n) v) +
      (fderiv ℝ proj x u : End n) (D x (proj x v)) = _
  rw [he]
  change proj x (D x ((fderiv ℝ proj x u : End n) v) +
    (fderiv ℝ D x u : End n) (proj x v)) + (fderiv ℝ proj x u : End n) (D x (proj x v)) = _
  rw [map_add]

set_option maxHeartbeats 500000 in
/-- Curvature commutator for the actual spherical covariant derivative in
two tangent slots. -/
theorem round_covD_covD_alternating (hn : 0 < n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {u v : Amb n}
    (hu : ⟪u,x⟫_ℝ = 0) (hv : ⟪v,x⟫_ℝ = 0) :
    covDTensor (covD Y) x u v - covDTensor (covD Y) x v u =
      (n : ℝ)⁻¹ • (⟪Y x,v⟫_ℝ • u - ⟪Y x,u⟫_ℝ • v) := by
  let P := proj x
  let D := fderiv ℝ Y x
  let L := fderiv ℝ (fderiv ℝ Y) x
  let dP := fderiv ℝ proj x
  have hP (w : Amb n) (hw : ⟪w,x⟫_ℝ = 0) : P w = w := by
    change proj x w = w
    rw [proj_apply,real_inner_comm w x,hw,zero_smul,smul_zero,sub_zero]
  have hPx : P x = 0 := proj_position_zero hn hx
  have hSym (a b : Amb n) : L a b = L b a :=
    (hY.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have hDY (w : Amb n) (hw : ⟪w,x⟫_ℝ = 0) : ⟪x,D w⟫_ℝ = -⟪Y x,w⟫_ℝ := by
    have hF : ContDiff ℝ ∞ (fun y => ⟪Y y,y⟫_ℝ) := hY.inner ℝ contDiff_id
    have h0 := fderiv_eqOn_round_tangent hn hF contDiff_const hYtan hx hw
    change fderiv ℝ (fun y => ⟪Y y,id y⟫_ℝ) x w =
      fderiv ℝ (fun _ : Amb n => (0 : ℝ)) x w at h0
    rw [fderiv_inner_apply ℝ (hY.differentiable (by simp) x) (differentiableAt_id (𝕜 := ℝ)),
      fderiv_id,ContinuousLinearMap.id_apply,fderiv_const_apply] at h0
    change ⟪Y x,w⟫_ℝ + ⟪D w,x⟫_ℝ = 0 at h0
    rw [real_inner_comm x (D w)] at h0
    linarith only [h0]
  have hCov (a b : Amb n) (ha : ⟪a,x⟫_ℝ = 0) (hb : ⟪b,x⟫_ℝ = 0) :
      covDTensor (covD Y) x a b =
        P (D (dP a b)) + P (L a b) + (n : ℝ)⁻¹ • (⟪Y x,b⟫_ℝ • a) := by
    change P ((fderiv ℝ (covD Y) x (P a)) (P b)) = _
    rw [hP a ha,hP b hb,covD_covD_ambient_expansion hY]
    change P (P (D (dP a b))+P (L a (P b))+dP a (D (P b))) = _
    rw [hP b hb,map_add,map_add,proj_idempotent hn hx,proj_idempotent hn hx]
    congr 1
    change P ((fderiv ℝ proj x a : End n) (D b)) = _
    rw [derivative_round_projection_apply,map_smul,map_add,map_smul,map_smul,hPx,hP a ha,hDY b hb,
      smul_zero,zero_add,neg_smul,neg_smul,smul_neg,neg_neg]
  have hd : dP u v = dP v u := by
    change (fderiv ℝ proj x u : End n) v = (fderiv ℝ proj x v : End n) u
    have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm _ _).trans hu
    have hv' : ⟪x,v⟫_ℝ = 0 := (real_inner_comm _ _).trans hv
    rw [derivative_round_projection_apply,derivative_round_projection_apply,hu',hv',
      zero_smul,zero_smul,add_zero,add_zero,real_inner_comm u v]
  rw [hCov u v hu hv,hCov v u hv hu,hd,hSym u v,smul_sub]
  abel

private theorem covDTensor_inner_symm_round (hn : 0 < n) {T : Amb n → End n}
    (hT : ContDiff ℝ ∞ T) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,T y v⟫_ℝ = ⟪v,T y u⟫_ℝ)
    (a b c : Amb n) :
    ⟪b,covDTensor T x a c⟫_ℝ = ⟪c,covDTensor T x a b⟫_ℝ := by
  let P := proj x
  let L := (innerSL ℝ (P b)).comp (ContinuousLinearMap.apply ℝ (Amb n) (P c))
  let M := (innerSL ℝ (P c)).comp (ContinuousLinearMap.apply ℝ (Amb n) (P b))
  have hEq (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : L (T y) = M (T y) :=
    hSym y hy _ _
  have hd := fderiv_eqOn_round_tangent hn (L.contDiff.comp hT) (M.contDiff.comp hT)
    hEq hx (proj_tangent hn hx a)
  have hD (N : End n →L[ℝ] ℝ) : fderiv ℝ (N ∘ T) x = N.comp (fderiv ℝ T x) :=
    (N.hasFDerivAt.comp x ((hT.differentiable (by simp) x).hasFDerivAt)).fderiv
  change (fderiv ℝ (L ∘ T) x) (P a) = (fderiv ℝ (M ∘ T) x) (P a) at hd
  rw [hD L,hD M] at hd
  change ⟪b,P ((fderiv ℝ T x (P a)) (P c))⟫_ℝ =
    ⟪c,P ((fderiv ℝ T x (P a)) (P b))⟫_ℝ
  rw [← proj_inner_swap,← proj_inner_swap]
  exact hd

/-- Actual Hessian curl, in arbitrary ambient slots. Each slot represents
its orthogonal projection onto the physical tangent space. -/
theorem round_hessS_curl_apply (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v w : Amb n) :
    ⟪u,covDTensor (hessS f) x v w⟫_ℝ - ⟪v,covDTensor (hessS f) x u w⟫_ℝ =
      (n : ℝ)⁻¹*(⟪gradS f x,u⟫_ℝ*⟪w,proj x v⟫_ℝ - ⟪gradS f x,v⟫_ℝ*⟪w,proj x u⟫_ℝ) := by
  let Y := gradS f
  let P := proj x
  have hT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : ⟪Y y,y⟫_ℝ = 0 := proj_tangent hn hy _
  have hSym (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (a b : Amb n) :
      ⟪a,hessS f y b⟫_ℝ = ⟪b,hessS f y a⟫_ℝ :=
    ((hessS_symmetric hn hy hf b a).symm.trans (real_inner_comm _ _)).symm
  have hCov (a b : Amb n) :
      covDTensor (hessS f) x (P a) (P b) = covDTensor (hessS f) x a b := by
    change P ((fderiv ℝ (hessS f) x (P (P a))) (P (P b))) = _
    rw [proj_idempotent hn hx,proj_idempotent hn hx]
    rfl
  have hP (a : Amb n) : ⟪Y x,P a⟫_ℝ = ⟪Y x,a⟫_ℝ := by
    change ⟪P (gradient f x),P a⟫_ℝ = _
    rw [proj_inner_swap,proj_idempotent hn hx,← proj_inner_swap]
    rfl
  have hAlt := round_covD_covD_alternating hn (contDiff_gradS hf) hT hx
    (proj_tangent hn hx v) (proj_tangent hn hx u)
  change covDTensor (hessS f) x (P v) (P u) - covDTensor (hessS f) x (P u) (P v) = _ at hAlt
  rw [hCov v u,hCov u v,hP u,hP v] at hAlt
  have h := congrArg (fun a : Amb n => ⟪w,a⟫_ℝ) hAlt
  change ⟪w,covDTensor (hessS f) x v u-covDTensor (hessS f) x u v⟫_ℝ = _ at h
  rw [inner_sub_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
  have hH : ContDiff ℝ ∞ (hessS f) := contDiff_covD (contDiff_gradS hf)
  rw [covDTensor_inner_symm_round hn hH hx hSym v u w,
    covDTensor_inner_symm_round hn hH hx hSym u v w]
  exact h

private theorem ortho_sq_sum (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) (v : Amb n) :
    (∑ i, ⟪v,b i⟫_ℝ ^ 2) = ‖v‖^2 := by
  calc
    _ = ∑ i, ⟪v,b i⟫_ℝ*⟪b i,v⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_two,real_inner_comm v (b i)]
    _ = _ := (b.sum_inner_mul_inner _ _).trans (real_inner_self_eq_norm_sq _)

set_option maxHeartbeats 650000 in
/-- Dimension-free bound for the true curl of a spherical Hessian. -/
theorem round_hessS_halfCurlSq_le (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roundTensorHalfCurlSq (hessS f) x ≤ 4*‖gradS f x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := proj x
  let a := fun i => ⟪gradS f x,e i⟫_ℝ
  let b := fun i k => ⟪e k,P (e i)⟫_ℝ
  let q := (n : ℝ)⁻¹
  have hA : (∑ i,a i^2) = ‖gradS f x‖^2 := ortho_sq_sum e _
  have hB : (∑ i,∑ k,b i k^2) = (n : ℝ)+1 := by
    rw [← hsSq_proj_eq hn hx]
    change _ = ‖Geometry.tensorCoordinates P‖^2
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    rfl
  have hFormula :
      roundTensorHalfCurlSq (hessS f) x =
      ∑ k,∑ i,∑ j,(1/2 : ℝ)*(q*(a i*b j k-a j*b i k))^2 := by
    unfold roundTensorHalfCurlSq
    simp only [Finset.mul_sum,columnCurl]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [round_hessS_curl_apply hn hf hx]
  have h₁ : (∑ k,∑ i,∑ j,a i^2*b j k^2) = ‖gradS f x‖^2*((n : ℝ)+1) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    rw [hA,Finset.sum_comm (f := fun k j => b j k^2),hB]
  have h₂ : (∑ k,∑ i,∑ j,a j^2*b i k^2) = ‖gradS f x‖^2*((n : ℝ)+1) := by
    calc
      _ = ∑ k,∑ i,∑ j,a i^2*b j k^2 := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := h₁
  have hQ : q^2*((n : ℝ)+1) ≤ 2 := by
    have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    change ((n : ℝ)⁻¹)^2*((n : ℝ)+1) ≤ 2
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [hN,mul_nonneg (sub_nonneg.mpr hN) hp.le]
  rw [hFormula]
  calc
    _ ≤ ∑ k,∑ i,∑ j,q^2*(a i^2*b j k^2+a j^2*b i k^2) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_pow]
      calc
        _ = q^2*((1/2 : ℝ)*(a i*b j k-a j*b i k)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          nlinarith only [sq_nonneg (a i*b j k+a j*b i k)]) (sq_nonneg q)
    _ = 2*(q^2*((n : ℝ)+1))*‖gradS f x‖^2 := by
      have hS : (∑ k,∑ i,∑ j,q^2*(a i^2*b j k^2+a j^2*b i k^2)) =
          q^2*(∑ k,∑ i,∑ j,(a i^2*b j k^2+a j^2*b i k^2)) := by
        simp only [Finset.mul_sum]
      rw [hS]
      simp only [Finset.sum_add_distrib,h₁,h₂]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg (‖gradS f x‖))
      norm_num at hh
      exact hh

end YauGap.Recovery
