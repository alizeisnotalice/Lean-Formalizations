module

public import Gap.Selection.RotationTensorJetGreen

@[expose] public noncomputable section

open Filter Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

abbrev SmoothTensorFields (n : ℕ) : Submodule ℝ (Amb n → End n) where
  carrier := {V | ContDiff ℝ ∞ V}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0 : End n))
    exact contDiff_const
  smul_mem' := by
    intro a V hV
    change ContDiff ℝ ∞ V at hV
    exact hV.const_smul a

theorem smoothTensor (V : SmoothTensorFields n) : ContDiff ℝ ∞ V.val := by
  have h := V.property
  change ContDiff ℝ ∞ V.val at h
  exact h

theorem tensorLieDerivative_add_fields (K : End n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    tensorLieDerivative K (V+W) x = tensorLieDerivative K V x+tensorLieDerivative K W x := by
  unfold tensorLieDerivative
  rw [fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)]
  change fderiv ℝ V x (K x)+fderiv ℝ W x (K x)+(V x+W x)*K-K*(V x+W x) = _
  rw [add_mul,mul_add]
  abel

theorem tensorLieDerivative_smul_field (a : ℝ) (K : End n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    tensorLieDerivative K (a • V) x = a • tensorLieDerivative K V x := by
  have h := tensorLieDerivative_scalar_mul K (contDiff_const (c := a)) hV x
  have hz : (0 : Amb n →L[ℝ] ℝ) (K x) = 0 := rfl
  rw [fderiv_const_apply,hz] at h
  have hs : (0 : ℝ) • V x = 0 := zero_smul ℝ (V x)
  change tensorLieDerivative K (a • V) x = (0 : ℝ) • V x + a • tensorLieDerivative K V x at h
  rw [hs,zero_add] at h
  exact h

end YauGap.Selection
