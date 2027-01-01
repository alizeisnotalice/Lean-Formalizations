module
public import R604.ActualPlaneArbitraryFrame
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace R604
open Set Matrix
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def planeFrameMatrix {n d:ℕ}(v:Fin d→Ambient n):Matrix (Fin n) (Fin d) ℝ:=
  fun i j=>v j i

theorem planeFrameMatrix_gram {n d:ℕ}(v:Fin d→Ambient n)(h:Orthonormal ℝ v):
    (planeFrameMatrix v)ᵀ*planeFrameMatrix v=1:=by
  ext i j
  have H:=orthonormal_iff_ite.mp h i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at H
  simpa [Matrix.mul_apply,planeFrameMatrix,dotProduct,Matrix.one_apply,mul_comm] using H

/-- A genuine full-column orthonormal frame has a nonzero row
minor. Multilinearity of determinant expands the Gram determinant
over all finite row selections; if every minor were zero it would
contradict det(BᵀB)=1. -/
theorem actual_frame_nonzero_minor {n d:ℕ}(B:Matrix (Fin n) (Fin d) ℝ)(hB:Bᵀ*B=1):
    ∃e:Fin d→Fin n,(B.submatrix e id).det≠0:=by
  by_contra! h
  let T:= (Matrix.detRowAlternating : (Fin d→ℝ) [⋀^(Fin d)]→ₗ[ℝ] ℝ).toMultilinearMap
  let F:Fin d→Fin n→Fin d→ℝ:=fun i j=> B j i • B j
  have hEq:(Bᵀ*B)=fun i=>∑j:Fin n,F i j:=by
    ext i k
    simp [F,Matrix.mul_apply,Finset.sum_apply]
  have H:(Bᵀ*B).det=∑e:Fin d→Fin n,(T (fun i=>F i (e i))):=by
    rw [hEq]
    exact T.map_sum F
  have hTerm:∀e:Fin d→Fin n,T (fun i=>F i (e i))=0:=by
    intro e
    change T (fun i=>B (e i) i • B (e i))=0
    rw [T.map_smul_univ]
    change (∏i:Fin d,B (e i) i) • (B.submatrix e id).det=0
    rw [h e,smul_zero]
  simp only [hB,Matrix.det_one,hTerm,Finset.sum_const_zero] at H
  norm_num at H

/-- The row selection attaining greatest absolute determinant
can be taken injective, and its actual graph coefficients are all
bounded by one. This uses Cramer's row replacement identity,
not a condition number premise. -/
theorem actual_frame_max_minor_graph {n d:ℕ}(B:Matrix (Fin n) (Fin d) ℝ)(hB:Bᵀ*B=1):
    ∃e:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,
      (B.submatrix e id).det≠0∧J=B*(B.submatrix e id)⁻¹∧
      J.submatrix e id=1∧∀i j,|J i j|≤1:=by
  obtain ⟨e₀,he₀⟩:=actual_frame_nonzero_minor B hB
  have hNon:(Finset.univ:Finset (Fin d→Fin n)).Nonempty:=⟨e₀,Finset.mem_univ _⟩
  obtain ⟨e,he,hMax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin d→Fin n))
    (fun e=>|(B.submatrix e id).det|) hNon
  have hDet:(B.submatrix e id).det≠0:=
    abs_pos.mp ((abs_pos.mpr he₀).trans_le (hMax e₀ (Finset.mem_univ _)))
  have hInj:Function.Injective e:=by
    intro i j hij
    by_contra! hne
    apply hDet
    exact Matrix.det_zero_of_row_eq hne (funext (fun k=>congrArg (fun t=>B t k) hij))
  let E:Fin d↪Fin n:=⟨e,hInj⟩
  let A:=B.submatrix e id
  let J:=B*A⁻¹
  have hU:IsUnit A.det:=isUnit_iff_ne_zero.mpr hDet
  have hPivot:J.submatrix E id=1:=by
    have H:J.submatrix E id=A*A⁻¹:=by ext i j;rfl
    rw [H,Matrix.mul_nonsing_inv _ hU]
  refine ⟨E,J,hDet,rfl,hPivot,?_⟩
  intro i j
  have hC:=congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose A (B i) hU) j
  have hCJ:A.det*J i j=(A.updateRow j (B i)).det:=by
    rw [←Matrix.cramer_transpose_apply]
    exact hC
  have hRow:(A.updateRow j (B i))=B.submatrix (Function.update e j i) id:=by
    ext a b
    by_cases hh:a=j <;> simp [Matrix.updateRow_apply,Function.update,hh,A]
  have hM:|(A.updateRow j (B i)).det|≤|A.det|:=by
    rw [hRow]
    exact hMax _ (Finset.mem_univ _)
  rw [←hCJ,abs_mul] at hM
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hM) (abs_pos.mpr hDet)

end
end R604
