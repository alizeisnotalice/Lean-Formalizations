module
public import R545.ActualGraphCoordinates
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def paraboloidHeight {d:ℕ}(x:EVec d):ℝ:=‖x‖^2

theorem paraboloidHeight_contDiff {d k:ℕ}:ContDiff ℝ k (paraboloidHeight (d:=d)):=
  contDiff_norm_sq ℝ

theorem paraboloidHeight_gradient {d:ℕ}(x:EVec d):
    fderiv ℝ (paraboloidHeight (d:=d)) x=(2:ℝ)•innerSL ℝ x:=by
  change fderiv ℝ (fun y:EVec d=>‖y‖^2) x=(2:ℝ)•innerSL ℝ x
  rw[fderiv_norm_sq_apply]
  exact (Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x)).symm

theorem paraboloidHeight_gradient_norm {d:ℕ}(x:EVec d):
    ‖fderiv ℝ (paraboloidHeight (d:=d)) x‖=2*‖x‖:=by
  rw[paraboloidHeight_gradient,norm_smul,innerSL_apply_norm]
  norm_num

theorem paraboloidHeight_fderiv_map {d:ℕ}:
    fderiv ℝ (paraboloidHeight (d:=d))=((2:ℝ)•(innerSL ℝ (E:=EVec d)):EVec d→L[ℝ](EVec d→L[ℝ]ℝ)):=by
  funext x
  exact paraboloidHeight_gradient x

theorem paraboloidHeight_hessian_bound {d:ℕ}(x:EVec d):
    ‖iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d)) x‖≤2:=by
  rw[←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,paraboloidHeight_fderiv_map,
    ((2:ℝ)•(innerSL ℝ (E:=EVec d)):EVec d→L[ℝ](EVec d→L[ℝ]ℝ)).fderiv,norm_smul]
  norm_num
  exact norm_innerSL_le ℝ (E:=EVec d)

theorem paraboloidHeight_hessian_apply {d:ℕ}(x:EVec d)(v:Fin 2→EVec d):
    iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d)) x v=2*⟪v 0,v 1⟫:=by
  rw[iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,continuousMultilinearCurryRightEquiv_symm_apply',
    iteratedFDeriv_one_apply,paraboloidHeight_fderiv_map,
    ((2:ℝ)•(innerSL ℝ (E:=EVec d)):EVec d→L[ℝ](EVec d→L[ℝ]ℝ)).fderiv]
  simp [two_smul,two_mul,Fin.init]
  rfl

theorem paraboloidHeight_hessian_uniform {d:ℕ}:UniformContinuous (iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d))):=by
  have h:iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d))=(fun _=>iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d)) 0):=by
    funext x
    ext v
    rw[paraboloidHeight_hessian_apply,paraboloidHeight_hessian_apply]
  rw[h];exact uniformContinuous_const

end
end R545.Actual
