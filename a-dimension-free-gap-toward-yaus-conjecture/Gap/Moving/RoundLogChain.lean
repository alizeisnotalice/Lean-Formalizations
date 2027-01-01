module

public import Gap.Moving.RoundChain
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public noncomputable section

open InnerProductSpace Filter
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ}

/-- The first and second round derivatives of the logarithm require only
local positivity and twice differentiability of the underlying test. -/
theorem round_log_chain (hn : 0 < n) {v : Amb n → ℝ} (hv : Differentiable ℝ v)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hp : 0 < v x)
    (hvG : DifferentiableAt ℝ (gradS v) x) :
    gradS (Real.log ∘ v) x = (v x)⁻¹ • gradS v x ∧
      lapS (Real.log ∘ v) x = (v x)⁻¹*lapS v x - ((v x)^2)⁻¹*‖gradS v x‖^2 := by
  let Z := gradS v
  let a := fun y => (v y)⁻¹
  let e := ((v x)^2)⁻¹
  have hf (y : Amb n) (hy : 0 < v y) : gradS (Real.log ∘ v) y = a y • Z y := by
    have hd := ((hv y).hasFDerivAt.log hy.ne').fderiv
    change fderiv ℝ (Real.log ∘ v) y = _ at hd
    unfold gradS gradient Z a
    rw [hd,map_smul,map_smul]
    rfl
  have hEq : gradS (Real.log ∘ v) =ᶠ[𝓝 x] fun y => a y • Z y := by
    filter_upwards [(hv x).continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact hf y hy
  have ha := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x (hv x).hasFDerivAt
  change HasFDerivAt a _ x at ha
  have hP := (ha.smul hvG.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => a y • Z y) x = _ at hP
  have hfd : fderiv ℝ (gradS (Real.log ∘ v)) x =
      a x • fderiv ℝ Z x + ((-e : ℝ) • fderiv ℝ v x).smulRight (Z x) := by
    rw [hEq.fderiv_eq,hP]
  have hpz : proj x (Z x) = Z x := proj_idempotent hn hx _
  have hE : fderiv ℝ v x (Z x) = ‖Z x‖^2 := by
    rw [← inner_gradient_left,← real_inner_self_eq_norm_sq]
    change ⟪gradient v x,proj x (gradient v x)⟫_ℝ = ⟪proj x (gradient v x),proj x (gradient v x)⟫_ℝ
    conv_rhs => rw [proj_inner_swap,proj_idempotent hn hx]
  have hRank : (proj x).comp ((((-e : ℝ) • fderiv ℝ v x).smulRight (Z x)).comp (proj x)) =
      (((-e : ℝ) • fderiv ℝ v x).comp (proj x)).smulRight (Z x) := by
    apply ContinuousLinearMap.ext
    intro z
    change proj x ((((-e : ℝ) • fderiv ℝ v x) (proj x z)) • Z x) =
      (((-e : ℝ) • fderiv ℝ v x) (proj x z)) • Z x
    rw [map_smul,hpz]
  refine ⟨hf x hp,?_⟩
  have hCov : covD (gradS (Real.log ∘ v)) x = a x • covD Z x +
      (((-e : ℝ) • fderiv ℝ v x).comp (proj x)).smulRight (Z x) := by
    unfold covD
    rw [hfd,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,hRank]
  change LinearMap.trace ℝ (Amb n) (covD (gradS (Real.log ∘ v)) x).toLinearMap = _
  rw [hCov,ContinuousLinearMap.toLinearMap_add,map_add,ContinuousLinearMap.toLinearMap_smul,map_smul]
  have heq : ((((-e : ℝ) • fderiv ℝ v x).comp (proj x)).smulRight (Z x)).toLinearMap =
      (((-e : ℝ) • fderiv ℝ v x).comp (proj x)).toLinearMap.smulRight (Z x) := rfl
  rw [heq,LinearMap.trace_smulRight]
  change a x * lapS v x + (-e)*fderiv ℝ v x (proj x (Z x)) = _
  rw [hpz,hE]
  dsimp [a,e]
  ring

end YauGap.Moving
