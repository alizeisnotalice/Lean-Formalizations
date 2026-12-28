module
public import R545.ActualNormalizedGraphDerivatives
public import R545.ActualLatticeMass
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric Matrix Module R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def graphProjectCLM (d:ℕ):EVec (d+1)→L[ℝ]EVec d:=
  LinearMap.toContinuousLinearMap {
    toFun:=graphBase
    map_add':=by intro x y;ext i;rfl
    map_smul':=by intro c x;ext i;rfl}

theorem graphProjectCLM_apply {d:ℕ}(x:EVec (d+1)):graphProjectCLM d x=graphBase x:=rfl

theorem graphProjectCLM_norm (d:ℕ):‖graphProjectCLM d‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw[graphProjectCLM_apply,one_mul]
  have H:=graphAppend_base_norm_le (graphBase x) (graphHeight x)
  rw[graphAppend_decomp] at H
  exact H

def graphShear {d:ℕ}(L:EVec d→L[ℝ]ℝ):EVec (d+1)→L[ℝ] EVec (d+1):=
  ContinuousLinearMap.id ℝ _+(graphVerticalCLM d).comp (L.comp (graphProjectCLM d))

theorem graphShear_apply {d:ℕ}(L:EVec d→L[ℝ]ℝ)(x:EVec (d+1)):
    graphShear L x=graphAppend (graphBase x) (graphHeight x+L (graphBase x)):=by
  change x+graphAppend 0 (L (graphBase x))=_
  calc
    _=graphAppend (graphBase x) (graphHeight x)+graphAppend 0 (L (graphBase x)):=by rw[graphAppend_decomp]
    _=_:=by rw[graphAppend_add,add_zero]

theorem graphShear_norm {d:ℕ}(L:EVec d→L[ℝ]ℝ):‖graphShear L‖≤1+‖L‖:=by
  unfold graphShear
  refine (norm_add_le _ _).trans ?_
  have h1:=ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=EVec (d+1))
  have h2:=ContinuousLinearMap.opNorm_comp_le (graphVerticalCLM d) (L.comp (graphProjectCLM d))
  have h3:=ContinuousLinearMap.opNorm_comp_le L (graphProjectCLM d)
  refine add_le_add h1 (h2.trans ?_)
  exact (mul_le_mul (graphVerticalCLM_norm d) (h3.trans (by
    simpa using mul_le_mul_of_nonneg_left (graphProjectCLM_norm d) (norm_nonneg L)))
    (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem graphShear_basis_unchanged {d:ℕ}(L:EVec d→L[ℝ]ℝ)(i:Fin d)(j:Fin (d+1)):
    graphShear L (EuclideanSpace.basisFun (Fin (d+1)) ℝ j) i.castSucc=
    (EuclideanSpace.basisFun (Fin (d+1)) ℝ j) i.castSucc:=by
  rw[graphShear_apply,graphAppend_castSucc];rfl

theorem graphShear_last_basis {d:ℕ}(L:EVec d→L[ℝ]ℝ):
    graphShear L (EuclideanSpace.basisFun (Fin (d+1)) ℝ (Fin.last d))=
    EuclideanSpace.basisFun (Fin (d+1)) ℝ (Fin.last d):=by
  have he:graphBase (EuclideanSpace.basisFun (Fin (d+1)) ℝ (Fin.last d))=0:=by
    ext i
    change (EuclideanSpace.basisFun (Fin (d+1)) ℝ (Fin.last d)) i.castSucc=0
    simp[EuclideanSpace.basisFun_apply,Fin.castSucc_ne_last]
  rw[graphShear_apply,he,map_zero,add_zero,←he,graphAppend_decomp]

theorem graphShear_det {d:ℕ}(L:EVec d→L[ℝ]ℝ):LinearMap.det (graphShear L).toLinearMap=1:=by
  let B:Basis (Fin (d+1)) ℝ (EVec (d+1)):=(EuclideanSpace.basisFun (Fin (d+1)) ℝ).toBasis
  let M:=LinearMap.toMatrix B B (graphShear L).toLinearMap
  have hEntry(i j:Fin (d+1)):M i j=graphShear L (EuclideanSpace.basisFun (Fin (d+1)) ℝ j) i:=by
    dsimp only[M]
    rw[LinearMap.toMatrix_apply]
    simp[B]
  have hTri:M.IsLowerTriangular:=by
    intro i j hij
    change i<j at hij
    revert hij
    refine Fin.lastCases ?_ (fun k=>?_) i
    · intro hij
      exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
    · intro hij
      rw[hEntry,graphShear_basis_unchanged]
      have hne:k.castSucc≠j:=ne_of_lt hij
      simp[EuclideanSpace.basisFun_apply, hne,Ne.symm hne]
  rw[←LinearMap.det_toMatrix B,Matrix.det_of_isLowerTriangular _ hTri]
  apply Finset.prod_eq_one
  intro i _
  rw[hEntry]
  refine Fin.lastCases ?_ (fun k=>?_) i
  · rw[graphShear_last_basis];simp[EuclideanSpace.basisFun_apply]
  · rw[graphShear_basis_unchanged];simp[EuclideanSpace.basisFun_apply]

theorem graphMap_normalized_affine {d:ℕ}(g:EVec d→ℝ)(z x:EVec d):
    graphMap g x=graphAppend z (g z)+graphShear (fderiv ℝ g z) (normalizedGraph g z (x-z)):=by
  rw[graphShear_apply]
  have hBase:graphBase (normalizedGraph g z (x-z))=x-z:=by
    ext i;simp[normalizedGraph,graphMap,graphBase,graphAppend]
  have hHeight:graphHeight (normalizedGraph g z (x-z))=normalizedGraphHeight g z (x-z):=by
    simp[normalizedGraph,graphMap,graphHeight,graphAppend]
  rw[hBase,hHeight,graphAppend_add]
  unfold graphMap normalizedGraphHeight
  congr 1
  · abel
  · rw[show z+(x-z)=x by abel];ring

end
end R545.Actual
