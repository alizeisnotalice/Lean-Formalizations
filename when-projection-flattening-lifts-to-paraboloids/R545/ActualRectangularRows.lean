module
public import R543.ActualGramDet
public import R545.ActualNormalizedBlocks
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric Matrix R543.Actual R543.GroupedConvolution InnerProductSpace
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace InnerProduct
noncomputable section
set_option maxHeartbeats 6000000

abbrev BlockVector (b d:ℕ) := EuclideanSpace ℝ (Fin b × Fin d)

def actualRow {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ) (i:Fin n):BlockVector b d :=
  WithLp.toLp 2 (A.row i)

def actualMinor {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (j:Fin n → Fin b×Fin d):Matrix (Fin n) (Fin n) ℝ:=A.submatrix id j

theorem actual_rows_independent {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (j:Fin n → Fin b×Fin d) (h: (actualMinor A j).det≠0):
    LinearIndependent ℝ (actualRow A):=by
  let proj:BlockVector b d →ₗ[ℝ] (Fin n → ℝ):={
    toFun := fun x i=>x (j i)
    map_add' := by intro x y;ext i;rfl
    map_smul' := by intro c x;ext i;rfl }
  apply LinearIndependent.of_comp proj
  have hU:IsUnit (actualMinor A j):=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact Matrix.linearIndependent_row_iff_isUnit.mpr hU

theorem actual_orthonormal_expansion {I W:Type*}[Fintype I][DecidableEq I]
    [NormedAddCommGroup W][InnerProductSpace ℝ W]
    (q:I → W) (hq:Orthonormal ℝ q) (x:W) (hx:x∈Submodule.span ℝ (range q)):
    (∑i,⟪q i,x⟫ • q i)=x:=by
  refine Submodule.span_induction (p:=fun y _=>(∑i,⟪q i,y⟫ • q i)=y) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨j,rfl⟩:=hy
    simp [orthonormal_iff_ite.mp hq,ite_smul,Finset.sum_ite_eq',eq_comm]
  · simp
  · intro y z hy hz hy' hz'
    simp only [inner_add_right,add_smul,Finset.sum_add_distrib,hy',hz']
  · intro a y hy hy'
    simp only [real_inner_smul_right,mul_smul]
    rw[←Finset.smul_sum,hy']

def orthonormalRows {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ) (i:Fin n):BlockVector b d:=
  gramSchmidtNormed ℝ (actualRow A) i

def rowFactor {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ):Matrix (Fin n) (Fin n) ℝ:=
  fun i j=>⟪orthonormalRows A j,actualRow A i⟫

def rowNormalizedMatrix {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ):
    Matrix (Fin n) (Fin b×Fin d) ℝ:=fun i j=>orthonormalRows A i j

theorem row_normalized_orthonormal {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)):
    Orthonormal ℝ (orthonormalRows A):=gramSchmidtNormed_orthonormal h

theorem actual_row_factor_eq {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)):rowFactor A*rowNormalizedMatrix A=A:=by
  have hQ:=row_normalized_orthonormal A h
  have hmem (i:Fin n):actualRow A i∈Submodule.span ℝ (range (orthonormalRows A)):=by
    rw[show range (orthonormalRows A)=range (gramSchmidtNormed ℝ (actualRow A)) from rfl,
      span_gramSchmidtNormed_range,span_gramSchmidt]
    exact Submodule.subset_span (mem_range_self i)
  ext i j
  have hh:=congrArg (fun x:BlockVector b d=>x j)
    (actual_orthonormal_expansion (orthonormalRows A) hQ _ (hmem i))
  simpa only [Matrix.mul_apply,rowFactor,rowNormalizedMatrix,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,smul_eq_mul,actualRow,Matrix.row,WithLp.ofLp_toLp] using hh

theorem actual_row_normalized_identity {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)):rowNormalizedMatrix A*(rowNormalizedMatrix A)ᵀ=1:=by
  ext i j
  have hQ:=orthonormal_iff_ite.mp (row_normalized_orthonormal A h) i j
  rw[EuclideanSpace.inner_eq_star_dotProduct] at hQ
  simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,rowNormalizedMatrix,dotProduct,mul_comm] using hQ

/-- A crude determinant bound suffices; no Cauchy--Binet theorem is
assumed. Every normalized row coordinate has magnitude at most one. -/
theorem actual_row_minor_det_bound {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (h:LinearIndependent ℝ (actualRow A)) (j:Fin n → Fin b×Fin d):
    |(actualMinor (rowNormalizedMatrix A) j).det| ≤ Nat.factorial n:=by
  let Q:=actualMinor (rowNormalizedMatrix A) j
  have h1:∀i k,|Q i k| ≤ 1:=by
    intro i k
    exact (show |orthonormalRows A i (j k)| ≤ ‖orthonormalRows A i‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (orthonormalRows A i) (j k)).trans_eq
      ((row_normalized_orthonormal A h).norm_eq_one i)
  rw[Matrix.det_apply']
  calc
    _ ≤ ∑σ:Equiv.Perm (Fin n),|(↑(Equiv.Perm.sign σ):ℝ)*(∏i,Q (σ i) i)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_σ:Equiv.Perm (Fin n),(1:ℝ):=by
      apply Finset.sum_le_sum
      intro σ _
      rw[abs_mul,Finset.abs_prod]
      have hsign:|(↑(Equiv.Perm.sign σ):ℝ)|=1:=by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> simp[hσ]
      rw[hsign,one_mul]
      exact Finset.prod_le_one₀ (fun i _=>abs_nonneg _) (fun i _=>h1 _ _)
    _ = _:=by simp [Fintype.card_perm]

theorem actual_rowFactor_det_lower {n b d:ℕ}(A:Matrix (Fin n) (Fin b×Fin d) ℝ)
    (j:Fin n → Fin b×Fin d){u:ℝ}(hu:0 < u) (hdet:u ≤ |(actualMinor A j).det|):
    u/(Nat.factorial n:ℝ) ≤ |(rowFactor A).det|:=by
  have hn:(actualMinor A j).det≠0:=fun hh=>by rw[hh,abs_zero] at hdet;linarith
  have hLI:=actual_rows_independent A j hn
  have hEq:rowFactor A*actualMinor (rowNormalizedMatrix A) j=actualMinor A j:=by
    have hh:=congrArg (fun M=>actualMinor M j) (actual_row_factor_eq A hLI)
    ext i k
    simpa [actualMinor,Matrix.submatrix_apply,Matrix.mul_apply] using congrFun (congrFun hh i) k
  rw[←hEq,Matrix.det_mul,abs_mul] at hdet
  apply (div_le_iff₀ (by positivity:0 < (Nat.factorial n:ℝ))).mpr
  exact hdet.trans (mul_le_mul_of_nonneg_left (actual_row_minor_det_bound A hLI j) (abs_nonneg _))

end
end R545.Actual
