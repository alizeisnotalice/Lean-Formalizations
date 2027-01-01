module

public import Gap.Moving.SmoothWeakChain
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ}

theorem round_gradient_chain {f : Amb n → ℝ} {φ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hφ : Differentiable ℝ φ) :
    gradS (φ ∘ f) = fun x => deriv φ (f x) • gradS f x := by
  funext x
  unfold gradS
  rw [ambient_gradient_chain hf hφ,map_smul]

theorem round_lap_chain (hn : 0 < n) {f : Amb n → ℝ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    lapS (φ ∘ f) x = deriv φ (f x) * lapS f x +
      deriv (deriv φ) (f x) * ‖gradS f x‖^2 := by
  let Z := gradS f
  let g := fun y => deriv φ (f y)
  let v := fderiv ℝ g x
  have hg : ContDiff ℝ ∞ g :=
    ((show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv').comp hf
  have hD := (contDiff_gradS hf).differentiable (by simp) x
  have hProd : fderiv ℝ (fun y => g y • Z y) x = g x • fderiv ℝ Z x + v.smulRight (Z x) :=
    fderiv_fun_smul (hg.differentiable (by simp) x) hD
  have hPz : proj x (Z x) = Z x := by
    change proj x (proj x (gradient f x)) = proj x (gradient f x)
    exact proj_idempotent hn hx _
  have hRank : (proj x).comp ((v.smulRight (Z x)).comp (proj x)) =
      (v.comp (proj x)).smulRight (Z x) := by
    apply ContinuousLinearMap.ext
    intro z
    change proj x ((v (proj x z)) • Z x) = (v (proj x z)) • Z x
    rw [map_smul,hPz]
  have hCov : covD (fun y => g y • Z y) x =
      g x • covD Z x + (v.comp (proj x)).smulRight (Z x) := by
    unfold covD
    rw [hProd, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hRank]
  rw [lapS,round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
  change LinearMap.trace ℝ (Amb n) (covD (fun y => g y • Z y) x).toLinearMap = _
  rw [hCov,ContinuousLinearMap.toLinearMap_add,map_add,ContinuousLinearMap.toLinearMap_smul,
    map_smul]
  have hV : ((v.comp (proj x)).smulRight (Z x)).toLinearMap =
      (v.comp (proj x)).toLinearMap.smulRight (Z x) := rfl
  rw [hV,LinearMap.trace_smulRight]
  change g x * lapS f x + v (proj x (Z x)) = _
  rw [hPz]
  have hv : v = deriv (deriv φ) (f x) • fderiv ℝ f x := by
    change fderiv ℝ (deriv φ ∘ f) x = _
    have hdf := ((show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'.differentiable (by simp)
      (f x)).hasDerivAt
    exact (hdf.comp_hasFDerivAt x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have hE : fderiv ℝ f x (Z x) = ‖Z x‖^2 := by
    rw [← inner_gradient_left,← real_inner_self_eq_norm_sq]
    change ⟪gradient f x, proj x (gradient f x)⟫_ℝ =
      ⟪proj x (gradient f x),proj x (gradient f x)⟫_ℝ
    conv_rhs => rw [proj_inner_swap, proj_idempotent hn hx]
  rw [hv]
  change _ + deriv (deriv φ) (f x) * fderiv ℝ f x (Z x) = _
  rw [hE]

end YauGap.Moving
