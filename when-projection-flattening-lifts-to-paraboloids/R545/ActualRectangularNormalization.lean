module
public import R545.ActualRectangularRows
public import R543.ActualColumnBounds

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric Matrix R543.Actual R543.GroupedConvolution InnerProductSpace
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace InnerProduct
noncomputable section
set_option maxHeartbeats 7000000

def actualMatrixCLM {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ):EVec n→L[ℝ] EVec m:=
  A.toEuclideanLin.toContinuousLinearMap

theorem actualMatrixCLM_mul {k m n:ℕ}(A:Matrix (Fin k) (Fin m) ℝ) (B:Matrix (Fin m) (Fin n) ℝ):
    actualMatrixCLM (A*B)=(actualMatrixCLM A).comp (actualMatrixCLM B):=by
  apply ContinuousLinearMap.coe_injective
  change (A*B).toEuclideanLin=A.toEuclideanLin.comp B.toEuclideanLin
  simp only[Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis A B

theorem actualMatrixCLM_transpose {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ):
    actualMatrixCLM Aᵀ=ContinuousLinearMap.adjoint (actualMatrixCLM A):=by
  change Aᵀ.toEuclideanLin.toContinuousLinearMap=
    ContinuousLinearMap.adjoint A.toEuclideanLin.toContinuousLinearMap
  rw[←LinearMap.adjoint_toContinuousLinearMap]
  congr 1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

theorem actualMatrixCLM_col {m n:ℕ}(A:Matrix (Fin m) (Fin n) ℝ) (i:Fin n):
    actualMatrixCLM A (EuclideanSpace.basisFun (Fin n) ℝ i)=WithLp.toLp 2 (A.col i):=by
  change Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis A ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)=_
  rw[Matrix.toLin_self]
  ext j
  simp [PiLp.smul_apply,EuclideanSpace.basisFun_apply,Pi.single_apply,Finset.sum_ite_eq']

theorem actualMatrixCLM_det {n:ℕ}(A:Matrix (Fin n) (Fin n) ℝ):
    LinearMap.det (actualMatrixCLM A).toLinearMap=A.det:=by
  rw[←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr
  ext i j
  rw[LinearMap.toMatrix_apply]
  change ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr
    (actualMatrixCLM A (EuclideanSpace.basisFun (Fin n) ℝ j))) i=A i j
  rw[actualMatrixCLM_col]
  simp[Matrix.col]

def matrixBlock {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ) (k:Fin b):
    Matrix (Fin n) (Fin d) ℝ:=fun i j=>A i (k,j)

theorem actualBlock_gram_sum {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ):
    ∑k,(matrixBlock A k)*(matrixBlock A k)ᵀ=A*Aᵀ:=by
  ext i j
  simp[Matrix.mul_apply,matrixBlock,Fintype.sum_prod_type]

theorem actual_normalized_matrix_blocks {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)):
    normalizedBlocks (fun k=>actualMatrixCLM (matrixBlock (rowNormalizedMatrix A) k)):=by
  unfold normalizedBlocks
  simp_rw [←actualMatrixCLM_transpose,←actualMatrixCLM_mul]
  apply ContinuousLinearMap.coe_injective
  simp only [actualMatrixCLM,ContinuousLinearMap.toLinearMap_sum,
    LinearMap.coe_toContinuousLinearMap]
  rw[←map_sum,actualBlock_gram_sum,actual_row_normalized_identity A h]
  simp[Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]

theorem rowFactor_column_bound {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)){D:ℝ}(hD:0 ≤ D)
    (hRows:∀i,‖actualRow A i‖ ≤ D) (j:Fin n):
    ‖(WithLp.toLp 2 ((rowFactor A).col j):EVec n)‖ ≤ n*D:=by
  let z:EVec n:=WithLp.toLp 2 ((rowFactor A).col j)
  have hr (i:Fin n):|z i| ≤ D:=by
    show |⟪orthonormalRows A j,actualRow A i⟫| ≤ D
    exact (abs_real_inner_le_norm _ _).trans (by rw[(row_normalized_orthonormal A h).norm_eq_one];simpa using hRows i)
  have hz:‖z‖^2 ≤ (n:ℝ)*D^2:=by
    rw[EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑_i:Fin n,D^2:=Finset.sum_le_sum fun i _=>by simpa[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
      _ = _:=by simp
  by_cases hn:n=0
  · subst n;exact Fin.elim0 j
  · have hnr:1 ≤ (n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hz.trans (by nlinarith [sq_nonneg D, mul_nonneg (show 0 ≤ (n:ℝ)^2-n by nlinarith) (sq_nonneg D)])

structure ActualRowNormalization {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ) (D u:ℝ) where
  L : EVec n≃L[ℝ] EVec n
  P : Fin b → EVec d→L[ℝ] EVec n
  normalized : normalizedBlocks P
  factor : ∀k x,actualMatrixCLM (matrixBlock A k) x=L (P k x)
  upper : ‖L.toContinuousLinearMap‖ ≤ (n:ℝ)^2*D
  inverseUpper : ‖L.symm.toContinuousLinearMap‖ ≤ (n:ℝ)*((n:ℝ)*D)^(n-1)*(Nat.factorial n:ℝ)/u
  determinant : u/(Nat.factorial n:ℝ) ≤ |LinearMap.det L.toContinuousLinearMap.toLinearMap|

theorem actual_row_normalization {n b d:ℕ}(hn:0 < n)
    (A:Matrix (Fin n) (Fin b×Fin d) ℝ) (j:Fin n → Fin b×Fin d)
    {D u:ℝ}(hD:0 ≤ D) (hu:0 < u)
    (hRows:∀i,‖actualRow A i‖ ≤ D) (hdet:u ≤ |(actualMinor A j).det|):
    Nonempty (ActualRowNormalization A D u):=by
  have hne:(actualMinor A j).det≠0:=by intro hh;rw[hh,abs_zero] at hdet;linarith
  have hLI:=actual_rows_independent A j hne
  let M:=rowFactor A
  let f:Fin n → EVec n:=fun k=>WithLp.toLp 2 (M.col k)
  have hMap:columnMap f=actualMatrixCLM M:=by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro k
    change columnMap f (EuclideanSpace.basisFun (Fin n) ℝ k)=actualMatrixCLM M (EuclideanSpace.basisFun (Fin n) ℝ k)
    rw[columnMap_basis,actualMatrixCLM_col]
  have hDet:=actual_rowFactor_det_lower A j hu hdet
  have hDet':u/(Nat.factorial n:ℝ) ≤ |LinearMap.det (columnMap f).toLinearMap|:=by rw[hMap,actualMatrixCLM_det];exact hDet
  have hPos:0 < u/(Nat.factorial n:ℝ):=by positivity
  have hNe:LinearMap.det (columnMap f).toLinearMap≠0:=by intro hh;rw[hh,abs_zero] at hDet';linarith
  let L:=columnEquiv f hNe
  let P:=fun k=>actualMatrixCLM (matrixBlock (rowNormalizedMatrix A) k)
  have hL:L.toContinuousLinearMap=actualMatrixCLM M:=by rw[←hMap];rfl
  have hf:∀k,‖f k‖ ≤ n*D:=rowFactor_column_bound A hLI hD hRows
  have hInv:=columnEquiv_inverse_bound hn f hPos (show 0 ≤ (n:ℝ)*D by positivity) hf hDet' hNe
  refine ⟨⟨L,P,actual_normalized_matrix_blocks A hLI,?_,?_,?_,?_⟩⟩
  · intro k x
    have hh:matrixBlock A k=M*matrixBlock (rowNormalizedMatrix A) k:=by
      ext i l
      have h:=congrFun (congrFun (actual_row_factor_eq A hLI) i) (k,l)
      simpa [Matrix.mul_apply,matrixBlock,M] using h.symm
    rw[hh,actualMatrixCLM_mul,ContinuousLinearMap.comp_apply]
    change _=L.toContinuousLinearMap _
    rw[hL]
  · rw[hL,←hMap,pow_two]
    exact (columnMap_norm_bound f (show 0 ≤ (n:ℝ)*D by positivity) hf).trans_eq (by ring)
  · refine hInv.trans_eq ?_
    field_simp [hu.ne',show (n.factorial:ℝ)≠0 by positivity] <;> ring
  · rw[hL,actualMatrixCLM_det];exact hDet

end
end R545.Actual
