module

public import Gap.Geometry.TensorRoughDivergence

/-! # Pointwise scalar Bochner formula on the Ricci-one sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem covD_eqOn_round (hn : 0 < n) {Y Z : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Y y = Z y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    covD Y x = covD Z x := by
  ext1 u
  change proj x (fderiv ℝ Y x (proj x u)) = proj x (fderiv ℝ Z x (proj x u))
  rw [fderiv_eqOn_round_tangent hn hY hZ he hx (proj_tangent hn hx u)]

theorem roughLapVector_eqOn_round (hn : 0 < n) {Y Z : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Y y = Z y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roughLapVector Y x = roughLapVector Z x := by
  have hEq := fun y hy => covD_eqOn_round hn hY hZ he (x := y) hy
  unfold roughLapVector
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [covDTensor_eqOn_round hn (contDiff_covD hY) (contDiff_covD hZ) hEq hx]

theorem gradS_const_smul (a : ℝ) (f : Amb n → ℝ) (x : Amb n) :
    gradS (a • f) x = a • gradS f x := by
  unfold gradS gradient
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply,map_smul]

/-- The vector rough Laplacian acting on the gradient picks up one Ricci
term, with the convention that the scalar Laplacian is nonpositive. -/
theorem roughLapVector_gradS (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roughLapVector (gradS f) x = gradS (lapS f) x + gradS f x := by
  let V := fun y => f y • proj y
  let m : ℝ := (n : ℝ)+1
  have hV : ContDiff ℝ ∞ V := hf.smul contDiff_proj
  have hTan : TangentRoundTensor V := by
    intro y hy
    constructor
    · change f y • proj y y = 0
      rw [proj_position_zero hn hy,smul_zero]
    · intro v
      change ⟪f y • proj y v,y⟫_ℝ = 0
      rw [real_inner_smul_left,proj_tangent hn hy,mul_zero]
  have hSym (y : Amb n) (_hy : ‖y‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
      ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ := by
    change ⟪a,f y • proj y b⟫_ℝ = ⟪b,f y • proj y a⟫_ℝ
    rw [real_inner_smul_right,real_inner_smul_right,← proj_inner_swap,real_inner_comm (proj y a) b]
  have hDiv (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : divTensor V y = gradS f y :=
    divTensor_scalar_metric hn hf hy
  have hTrace (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : roundTensorTrace V y = (m • f) y := by
    change LinearMap.trace ℝ (Amb n) (f y • proj y).toLinearMap = m * f y
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_proj hn hy,smul_eq_mul,mul_comm]
  have hgrad : gradS (roundTensorTrace V) x = m • gradS f x :=
    (gradS_eqOn_round hn (contDiff_roundTensorTrace hV) (hf.const_smul m) hTrace hx).trans
      (gradS_const_smul m f x)
  have hRoughV : divTensor (roughLapTensor V) x = gradS (lapS f) x :=
    (divTensor_eqOn_round hn (roughLapTensor_contDiff hV) ((contDiff_lapS hf).smul contDiff_proj)
      (fun _ hy => roughLapTensor_scalar_metric hn hf hy) hx).trans
    (divTensor_scalar_metric hn (contDiff_lapS hf) hx)
  have h := divTensor_roughLapTensor hn hV hTan hSym hx
  rw [hRoughV,hDiv x hx,roughLapVector_eqOn_round hn (contDiff_divTensor hV) (contDiff_gradS hf) hDiv hx,
    hgrad,smul_smul] at h
  have hc : (((n : ℝ)+2)/(n : ℝ)) - (2/(n : ℝ))*m = -1 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only [m]
    field_simp
    ring
  rw [add_sub_assoc,← sub_smul,hc,neg_one_smul,← sub_eq_add_neg] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem roughLapVector_eq_divTensor_of_symm (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪covD Y y a,b⟫_ℝ = ⟪a,covD Y y b⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roughLapVector Y x = divTensor (covD Y) x := by
  let A : End n →L[ℝ] End n :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hE (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : A (covD Y y) = covD Y y := by
    ext1 u
    apply ext_inner_right ℝ
    intro v
    change ⟪(covD Y y).adjoint u,v⟫_ℝ = ⟪covD Y y u,v⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,hSym y hy]
  have hP (u : Amb n) :
      (fderiv ℝ (covD Y) x (proj x u)).adjoint = fderiv ℝ (covD Y) x (proj x u) := by
    have h := fderiv_eqOn_round_tangent hn (A.contDiff.comp (contDiff_covD hY))
      (contDiff_covD hY) hE hx (proj_tangent hn hx u)
    have hd := A.hasFDerivAt.comp x (((contDiff_covD hY).differentiable (by simp) x).hasFDerivAt)
    rw [hd.fderiv] at h
    exact h
  unfold roughLapVector divTensor
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  change proj x (fderiv ℝ (covD Y) x (proj x (e i)) (proj x (e i))) =
    proj x ((fderiv ℝ (covD Y) x (proj x (e i))).adjoint (proj x (e i)))
  rw [hP]

theorem divTensor_hessS (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (hessS f) x = gradS (lapS f) x + gradS f x := by
  change divTensor (covD (gradS f)) x = _
  rw [← roughLapVector_eq_divTensor_of_symm hn (contDiff_gradS hf)
    (fun y hy => hessS_symmetric hn hy hf) hx, roughLapVector_gradS hn hf hx]

private theorem gradS_normSq_gradS (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    gradS (fun y => ‖gradS f y‖^2) x = (2 : ℝ) • hessS f x (gradS f x) := by
  let Y := gradS f
  have hY := contDiff_gradS hf
  apply ext_inner_right ℝ
  intro u
  have q : HasFDerivAt (fun y => ‖Y y‖^2) _ x :=
    ((hY.differentiable (by simp) x).hasFDerivAt).norm_sq
  have hg : ContinuousLinearMap.comp (toDual ℝ (Amb n) (gradient (fun y => ‖Y y‖^2) x))
      (proj x) = (fderiv ℝ (fun y => ‖Y y‖^2) x).comp (proj x) := by
    congr 1
    exact q.differentiableAt.hasGradientAt.hasFDerivAt.fderiv.symm
  change ⟪proj x (gradient (fun y => ‖Y y‖^2) x),u⟫_ℝ =
    ⟪(2 : ℝ) • hessS f x (Y x),u⟫_ℝ
  rw [proj_inner_swap, real_inner_smul_left]
  change (toDual ℝ (Amb n) (gradient (fun y => ‖Y y‖^2) x)).comp (proj x) u = _
  rw [hg,q.fderiv]
  simp only [ContinuousLinearMap.comp_apply, two_nsmul, add_apply, innerSL_apply_apply, ← two_mul]
  change 2 * ⟪Y x,fderiv ℝ Y x (proj x u)⟫_ℝ = _
  have hP : proj x (Y x) = Y x := proj_idempotent hn hx _
  rw [hessS_symmetric hn hx hf]
  change 2 * ⟪Y x,fderiv ℝ Y x (proj x u)⟫_ℝ =
    2 * ⟪Y x,proj x (fderiv ℝ Y x (proj x u))⟫_ℝ
  rw [← proj_inner_swap,hP]

/-- The physical pointwise Bochner identity, including Ricci exactly one. -/
theorem pointwise_round_bochner (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS (fun y => ‖gradS f y‖^2) x =
      2 * ⟪gradS (lapS f) x,gradS f x⟫_ℝ + 2 * ‖gradS f x‖^2 +
      2 * hsSq (hessS f x) := by
  let Y := gradS f
  let T := hessS f
  have hY := contDiff_gradS hf
  have hT : ContDiff ℝ ∞ T := contDiff_covD hY
  have hQ : ContDiff ℝ ∞ (fun y => ‖Y y‖^2) := hY.norm_sq ℝ
  have hP : ContDiff ℝ ∞ (fun y => T y (Y y)) := hT.clm_apply hY
  have hD := covD_eqOn_round hn (contDiff_gradS hQ) (hP.const_smul (2 : ℝ))
    (fun _ hy => gradS_normSq_gradS hn hf hy) hx
  have hScale : covD (fun y => (2 : ℝ) • T y (Y y)) x = (2 : ℝ) • covD (fun y => T y (Y y)) x := by
    ext1 v
    change proj x (fderiv ℝ ((2 : ℝ) • (fun y => T y (Y y))) x (proj x v)) = _
    rw [fderiv_const_smul_field]
    exact map_smul (proj x) (2 : ℝ) _
  have hLap : lapS (fun y => ‖gradS f y‖^2) x = 2 * divS (fun y => T y (Y y)) x := by
    change LinearMap.trace ℝ (Amb n) (covD (gradS (fun y => ‖Y y‖^2)) x).toLinearMap = _
    rw [hD,hScale,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
    rfl
  have ht := proj_tangent hn hx (gradient f x)
  have hTan (u : Amb n) : ⟪T x u,x⟫_ℝ = 0 := proj_tangent hn hx _
  have hRad : T x x = 0 := by
    change proj x (fderiv ℝ Y x (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  rw [hLap, divS_tensor_apply hn hT hY hx ht hTan hRad (hessS_symmetric hn hx hf),
    show covD Y x = T x from rfl, real_inner_self_eq_norm_sq, divTensor_hessS hn hf hx,
    inner_add_left, real_inner_self_eq_norm_sq, ← hsSq]
  ring

end YauGap.Geometry
