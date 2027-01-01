module

public import Gap.Endpoint.WeakExteriorWedge
public import Gap.Recovery.RoundSkew
public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

def antisymmetricGradient (f g : Amb n → ℝ) (x : Amb n) : Amb n :=
  f x • gradS g x-g x • gradS f x

def antisymmetricHessian (f g : Amb n → ℝ) (x : Amb n) : End n :=
  f x • hessS g x-g x • hessS f x

def antisymmetricGradientTensor (u v : Amb n) : End n :=
  (innerSL ℝ u).smulRight v-(innerSL ℝ v).smulRight u

theorem antisymmetricGradient_smooth {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (antisymmetricGradient f g) :=
  (hf.smul (contDiff_gradS hg)).sub (hg.smul (contDiff_gradS hf))

theorem antisymmetricGradient_tangent (hn : 0 < n) (f g : Amb n → ℝ) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : ⟪antisymmetricGradient f g x,x⟫_ℝ = 0 := by
  unfold antisymmetricGradient
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪gradS f x,x⟫_ℝ=0 from proj_tangent hn hx _,
    show ⟪gradS g x,x⟫_ℝ=0 from proj_tangent hn hx _]
  ring

theorem covD_antisymmetricGradient (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    covD (antisymmetricGradient f g) x =
      antisymmetricHessian f g x+antisymmetricGradientTensor (gradS f x) (gradS g x) := by
  let df := gradS f
  let dg := gradS g
  have hdf := contDiff_gradS hf
  have hdg := contDiff_gradS hg
  unfold antisymmetricGradient antisymmetricHessian antisymmetricGradientTensor
  rw [covD_sub_smooth (Y := fun y => f y • gradS g y) (V := fun y => g y • gradS f y)
    (hf.smul hdg) (hg.smul hdf),
    covD_scalar_mul_tangent hf hdg (proj_tangent hn hx _),
    covD_scalar_mul_tangent hg hdf (proj_tangent hn hx _)]
  unfold hessS
  abel

theorem antisymmetricGradient_div (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divS (antisymmetricGradient f g) x=f x*lapS g x-g x*lapS f x := by
  exact divS_skew_gradient_pair hn hf hg hx

theorem antisymmetricHessian_symmetric (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (u v : Amb n) :
    ⟪antisymmetricHessian f g x u,v⟫_ℝ=⟪u,antisymmetricHessian f g x v⟫_ℝ := by
  unfold antisymmetricHessian
  change ⟪f x • hessS g x u-g x • hessS f x u,v⟫_ℝ =
    ⟪u,f x • hessS g x v-g x • hessS f x v⟫_ℝ
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [hessS_symmetric hn hx hf,hessS_symmetric hn hx hg]

theorem antisymmetricGradientTensor_skew (u v a b : Amb n) :
    ⟪antisymmetricGradientTensor u v a,b⟫_ℝ = -⟪a,antisymmetricGradientTensor u v b⟫_ℝ := by
  unfold antisymmetricGradientTensor
  change ⟪⟪u,a⟫_ℝ • v-⟪v,a⟫_ℝ • u,b⟫_ℝ =
    -⟪a,⟪u,b⟫_ℝ • v-⟪v,b⟫_ℝ • u⟫_ℝ
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm a v,real_inner_comm a u]
  ring

theorem antisymmetricGradientTensor_coord (u v : Amb n) :
    Geometry.tensorCoordinates (antisymmetricGradientTensor u v)=wedgeComponents u v := by
  ext ⟨i,j⟩
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change ⟪b j,⟪u,b i⟫_ℝ • v-⟪v,b i⟫_ℝ • u⟫_ℝ =
      ⟪b j,⟪u,b i⟫_ℝ • v⟫_ℝ-⟪b i,⟪u,b j⟫_ℝ • v⟫_ℝ
  simp only [inner_sub_right,real_inner_smul_right]
  rw [real_inner_comm v (b i),real_inner_comm u (b j)]
  ring

theorem antisymmetricGradient_sym_skew (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let D := orthonormalMatrix (covD (antisymmetricGradient f g) x)
    symPart D=orthonormalMatrix (antisymmetricHessian f g x) ∧
    skewPart D=orthonormalMatrix (antisymmetricGradientTensor (gradS f x) (gradS g x)) := by
  let H := antisymmetricHessian f g x
  let W := antisymmetricGradientTensor (gradS f x) (gradS g x)
  have hS := antisymmetricHessian_symmetric hn hf hg hx
  have hw := antisymmetricGradientTensor_skew (gradS f x) (gradS g x)
  rw [covD_antisymmetricGradient hn hf hg hx]
  constructor
  · ext i j
    change (⟪coordinateVector j,(H+W) (coordinateVector i)⟫_ℝ+
      ⟪coordinateVector i,(H+W) (coordinateVector j)⟫_ℝ)/2 =
        ⟪coordinateVector j,H (coordinateVector i)⟫_ℝ
    have hA (a : Amb n) : (H+W) a=H a+W a := rfl
    simp only [hA,inner_add_right]
    have hHs : ⟪coordinateVector j,H (coordinateVector i)⟫_ℝ =
        ⟪coordinateVector i,H (coordinateVector j)⟫_ℝ :=
      (real_inner_comm _ _).trans (hS _ _)
    have hWs : ⟪coordinateVector j,W (coordinateVector i)⟫_ℝ =
        -⟪coordinateVector i,W (coordinateVector j)⟫_ℝ :=
      (real_inner_comm _ _).trans (hw _ _)
    rw [hHs,hWs]
    ring
  · ext i j
    change (⟪coordinateVector j,(H+W) (coordinateVector i)⟫_ℝ-
      ⟪coordinateVector i,(H+W) (coordinateVector j)⟫_ℝ)/2 =
        ⟪coordinateVector j,W (coordinateVector i)⟫_ℝ
    have hA (a : Amb n) : (H+W) a=H a+W a := rfl
    simp only [hA,inner_add_right]
    have hHs : ⟪coordinateVector j,H (coordinateVector i)⟫_ℝ =
        ⟪coordinateVector i,H (coordinateVector j)⟫_ℝ :=
      (real_inner_comm _ _).trans (hS _ _)
    have hWs : ⟪coordinateVector j,W (coordinateVector i)⟫_ℝ =
        -⟪coordinateVector i,W (coordinateVector j)⟫_ℝ :=
      (real_inner_comm _ _).trans (hw _ _)
    rw [hHs,hWs]
    ring

end YauGap.Endpoint
