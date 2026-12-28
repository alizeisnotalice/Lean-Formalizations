module
public import R545.ActualGraphCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def normalizedGraphHeight {d:ℕ}(g:EVec d → ℝ)(z:EVec d)(x:EVec d):ℝ:=
  g (z+x)-g z-(fderiv ℝ g z) x

def normalizedGraph {d:ℕ}(g:EVec d → ℝ)(z:EVec d):EVec d→EVec (d+1):=
  graphMap (normalizedGraphHeight g z)

theorem normalizedGraphHeight_contDiff {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z:EVec d):
    ContDiff ℝ k (normalizedGraphHeight g z):=by
  unfold normalizedGraphHeight
  exact ((hg.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub (fderiv ℝ g z).contDiff

theorem normalizedGraph_contDiff {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z:EVec d):
    ContDiff ℝ k (normalizedGraph g z):=graphMap_contDiff _ (normalizedGraphHeight_contDiff g hg z)

theorem actual_clm_iteratedFDeriv_zero {d n:ℕ}(L:EVec d→L[ℝ]EVec n)
    (j:ℕ)(hj:2≤j)(x:EVec d):iteratedFDeriv ℝ j L x=0:=by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ l =>
      ext m
      rw[iteratedFDeriv_succ_apply_right]
      have he:(fun y:EVec d=>fderiv ℝ L y)=(fun _=>L):=by funext y;simp
      rw[he,iteratedFDeriv_const_of_ne (by omega)]
      rfl

theorem actual_scalar_clm_iteratedFDeriv_zero {d:ℕ}(L:EVec d→L[ℝ]ℝ)
    (j:ℕ)(hj:2≤j)(x:EVec d):iteratedFDeriv ℝ j L x=0:=by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ l =>
      ext m
      rw[iteratedFDeriv_succ_apply_right]
      have he:(fun y:EVec d=>fderiv ℝ L y)=(fun _=>L):=by funext y;simp
      rw[he,iteratedFDeriv_const_of_ne (by omega)]
      rfl

theorem normalizedGraphHeight_high_deriv {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z x:EVec d)
    (j:ℕ)(hj:2≤j)(hjk:j≤k):
    iteratedFDeriv ℝ j (normalizedGraphHeight g z) x=iteratedFDeriv ℝ j g (z+x):=by
  unfold normalizedGraphHeight
  have h1:ContDiff ℝ j (fun x:EVec d=>g (z+x)-g z):=
    ((hg.of_le (by exact_mod_cast hjk)).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  change iteratedFDeriv ℝ j ((fun y:EVec d=>g (z+y)-g z)-(⇑(fderiv ℝ g z))) x=_
  rw[iteratedFDeriv_sub_apply h1.contDiffAt ((fderiv ℝ g z).contDiff.contDiffAt),
    actual_scalar_clm_iteratedFDeriv_zero _ j hj,sub_zero,
    iteratedFDeriv_sub_const_apply (by omega) (g z),iteratedFDeriv_comp_add_left]

theorem normalizedGraph_high_deriv {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z x:EVec d)
    (j:ℕ)(hj:2≤j)(hjk:j≤k):
    iteratedFDeriv ℝ j (normalizedGraph g z) x=
      (graphVerticalCLM d).compContinuousMultilinearMap (iteratedFDeriv ℝ j g (z+x)):=by
  rw[normalizedGraph,graphMap_linear_sum]
  have h2:ContDiff ℝ j (normalizedGraphHeight g z):=
    (normalizedGraphHeight_contDiff g hg z).of_le (by exact_mod_cast hjk)
  have hF:ContDiff ℝ j (fun x=>graphVerticalCLM d (normalizedGraphHeight g z x)):=
    (graphVerticalCLM d).contDiff.comp h2
  change iteratedFDeriv ℝ j (⇑(graphBaseCLM d)+(fun x=>graphVerticalCLM d (normalizedGraphHeight g z x))) x=_
  rw[iteratedFDeriv_add_apply (graphBaseCLM d).contDiff.contDiffAt hF.contDiffAt,
    actual_clm_iteratedFDeriv_zero _ j hj,zero_add]
  change iteratedFDeriv ℝ j ((graphVerticalCLM d) ∘ normalizedGraphHeight g z) x=_
  rw[(graphVerticalCLM d).iteratedFDeriv_comp_left h2.contDiffAt le_rfl,
    normalizedGraphHeight_high_deriv g hg z x j hj hjk]

theorem normalizedGraph_high_deriv_norm {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z x:EVec d)
    (j:ℕ)(hj:2≤j)(hjk:j≤k):
    ‖iteratedFDeriv ℝ j (normalizedGraph g z) x‖≤‖iteratedFDeriv ℝ j g (z+x)‖:=by
  rw[normalizedGraph_high_deriv g hg z x j hj hjk]
  exact ((graphVerticalCLM d).norm_compContinuousMultilinearMap_le _).trans
    (by simpa using mul_le_mul_of_nonneg_right (graphVerticalCLM_norm d) (norm_nonneg (iteratedFDeriv ℝ j g (z+x))))

theorem normalizedGraph_high_deriv_difference {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(z x y:EVec d)
    (j:ℕ)(hj:2≤j)(hjk:j≤k):
    ‖iteratedFDeriv ℝ j (normalizedGraph g z) y-iteratedFDeriv ℝ j (normalizedGraph g z) x‖≤
    ‖iteratedFDeriv ℝ j g (z+y)-iteratedFDeriv ℝ j g (z+x)‖:=by
  rw[normalizedGraph_high_deriv g hg z y j hj hjk,normalizedGraph_high_deriv g hg z x j hj hjk]
  have he:(graphVerticalCLM d).compContinuousMultilinearMap (iteratedFDeriv ℝ j g (z+y))-
      (graphVerticalCLM d).compContinuousMultilinearMap (iteratedFDeriv ℝ j g (z+x))=
      (graphVerticalCLM d).compContinuousMultilinearMap (iteratedFDeriv ℝ j g (z+y)-iteratedFDeriv ℝ j g (z+x)):=by
    ext m;simp
  rw[he]
  exact ((graphVerticalCLM d).norm_compContinuousMultilinearMap_le _).trans
    (by simpa using mul_le_mul_of_nonneg_right (graphVerticalCLM_norm d) (norm_nonneg (iteratedFDeriv ℝ j g (z+y)-iteratedFDeriv ℝ j g (z+x))))

theorem normalizedGraph_derivative_uniform_Lipschitz {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)
    {B:ℝ}(hB:0≤B)(hDer:∀j:ℕ,2≤j→j≤k→∀x,‖iteratedFDeriv ℝ j g x‖≤B)
    (z:EVec d)(j:ℕ)(hj:1≤j)(hjk:j<k)(x y:EVec d):
    ‖iteratedFDeriv ℝ j (normalizedGraph g z) y-iteratedFDeriv ℝ j (normalizedGraph g z) x‖≤B*dist y x:=by
  let F:=normalizedGraph g z
  have hF:=normalizedGraph_contDiff g hg z
  have hAble:Differentiable ℝ (iteratedFDeriv ℝ j F):=hF.differentiable_iteratedFDeriv (by exact_mod_cast hjk)
  apply (convex_univ :Convex ℝ (univ:Set (EVec d))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _=>(hAble v).hasFDerivAt.hasFDerivWithinAt)
    (fun v _=>?_) (mem_univ x) (mem_univ y)
  rw[norm_fderiv_iteratedFDeriv]
  exact (normalizedGraph_high_deriv_norm g hg z v (j+1) (by omega) (by omega)).trans (hDer _ (by omega) (by omega) _)

theorem normalizedGraphHeight_derivative {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(hk:1≤k)(z x:EVec d):
    fderiv ℝ (normalizedGraphHeight g z) x=fderiv ℝ g (z+x)-fderiv ℝ g z:=by
  have hDiff := hg.differentiable (by exact_mod_cast (show k≠0 from by omega))
  unfold normalizedGraphHeight
  have h1:HasFDerivAt (fun y:EVec d=>g (z+y)) (fderiv ℝ g (z+x)) x :=
    (hDiff (z+x)).hasFDerivAt.comp x ((hasFDerivAt_const z x).add (hasFDerivAt_id x)) |>.congr_fderiv (by simp)
  exact ((h1.sub_const (g z)).sub (fderiv ℝ g z).hasFDerivAt).fderiv

theorem normalizedGraph_derivative_zero_bound {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(hk:1≤k)(z:EVec d):
    ‖fderiv ℝ (normalizedGraph g z) 0‖≤1:=by
  rw[normalizedGraph,graphMap_derivative _ _ ((normalizedGraphHeight_contDiff g hg z).differentiable (by exact_mod_cast (show k≠0 from by omega)) 0),
    normalizedGraphHeight_derivative g hg hk,add_zero,sub_self,ContinuousLinearMap.comp_zero,add_zero]
  exact graphBaseCLM_norm d

end
end R545.Actual
