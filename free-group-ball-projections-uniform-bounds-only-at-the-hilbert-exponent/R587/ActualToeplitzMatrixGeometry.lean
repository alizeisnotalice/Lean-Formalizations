module
public import R587.ActualCircleFullSupport
public import R587.ActualPositiveCompression
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder BigOperators Matrix.Norms.Elementwise
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def matrixEntryCLM (i j:Fin k): CStarMatrix (Fin k) (Fin k) A→L[ℂ]A:=
  LinearMap.mkContinuous
    {toFun:=fun M=>M i j
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl} 1
    (fun M=>by change ‖M i j‖≤1*‖M‖;rw [one_mul];exact norm_entry_le_norm)

theorem matrixEntryCLM_apply (i j:Fin k)(M:CStarMatrix (Fin k) (Fin k) A):
    matrixEntryCLM i j M=M i j:=rfl

theorem continuous_matrix_of_entries {X:Type*}[TopologicalSpace X]
    (f:X→CStarMatrix (Fin k) (Fin k) A)(h:∀i j,Continuous (fun x=>f x i j)):Continuous f:=by
  have H:Continuous (fun x=>ofMatrix.symm (f x)):=continuous_pi fun i=>continuous_pi fun j=>h i j
  exact ofMatrixL.continuous.comp H

def matrixDiag (X:A):CStarMatrix (Fin k) (Fin k) A:=ofMatrix (Matrix.diagonal (fun _=>X))

theorem matrixDiag_apply (X:A)(i j:Fin k):matrixDiag (k:=k) X i j=if i=j then X else 0:=rfl

def matrixDiagHom : A→⋆ₐ[ℂ]CStarMatrix (Fin k) (Fin k) A where
  toFun:=matrixDiag
  map_one':=by apply CStarMatrix.ext;intro i j;simp only [matrixDiag_apply,CStarMatrix.one_apply]
  map_zero':=by apply CStarMatrix.ext;intro i j;simp [matrixDiag_apply]
  map_add':=by intro X Y;apply CStarMatrix.ext;intro i j;rw [CStarMatrix.add_apply];simp only [matrixDiag_apply];split <;> simp
  map_mul':=by
    intro X Y
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.mul_apply,Finset.sum_eq_single i]
    · simp only [matrixDiag_apply,if_true]
      split <;> simp
    · intro b hb hbi
      rw [matrixDiag_apply,if_neg (Ne.symm hbi),zero_mul]
    · simp
  commutes':=by
    intro z
    have H:(algebraMap ℂ (CStarMatrix (Fin k) (Fin k) A)) z=z•1:=Algebra.algebraMap_eq_smul_one _
    rw [H,Algebra.algebraMap_eq_smul_one]
    apply CStarMatrix.ext
    intro i j
    simp only [matrixDiag_apply,CStarMatrix.smul_apply,CStarMatrix.one_apply]
    split <;> simp
  map_star':=by
    intro X
    apply CStarMatrix.ext
    intro i j
    simp only [matrixDiag_apply,CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply]
    by_cases h:i=j
    · simp [h]
    · simp [h,Ne.symm h]

theorem matrixDiag_norm (X:A):‖matrixDiag (k:=k) X‖≤‖X‖:=
  NonUnitalStarAlgHom.norm_apply_le (matrixDiagHom (k:=k)).toNonUnitalStarAlgHom X

theorem matrixDiag_continuous : Continuous (matrixDiag (A:=A) (k:=k)):=by
  apply continuous_matrix_of_entries
  intro i j
  simp_rw [matrixDiag_apply]
  split <;> fun_prop

def toeplitzMatrixWeight (z:Circle):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (fun i j=>circleMode ((j:ℤ)-(i:ℤ)) z•(1:A))

theorem toeplitzMatrixWeight_apply (z:Circle)(i j:Fin k):
    toeplitzMatrixWeight (A:=A) z i j=circleMode ((j:ℤ)-(i:ℤ)) z•(1:A):=rfl

theorem toeplitzMatrixWeight_continuous:Continuous (toeplitzMatrixWeight (A:=A) (k:=k)):=by
  apply continuous_matrix_of_entries
  intro i j
  exact (circleMode ((j:ℤ)-(i:ℤ))).continuous.smul continuous_const

theorem toeplitzMatrixWeight_commute (z:Circle)(Y:A):Commute (toeplitzMatrixWeight (k:=k) z) (matrixDiag Y):=by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.mul_apply,CStarMatrix.mul_apply,Finset.sum_eq_single j,Finset.sum_eq_single i]
  · simp only [matrixDiag_apply,if_true,toeplitzMatrixWeight_apply,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  · intro b hb hbi
    rw [matrixDiag_apply,if_neg (Ne.symm hbi),zero_mul]
  · simp
  · intro b hb hbj
    rw [matrixDiag_apply,if_neg hbj,mul_zero]
  · simp

def toeplitzMatrixRow (hk:0<k)(z:Circle):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (fun i j=>if i=(⟨0,hk⟩:Fin k) then circleMode (j:ℤ) z•(1:A) else 0)

theorem toeplitzMatrixRow_apply (hk:0<k)(z:Circle)(i j:Fin k):
    toeplitzMatrixRow (A:=A) hk z i j=if i=(⟨0,hk⟩:Fin k) then circleMode (j:ℤ) z•(1:A) else 0:=rfl

theorem toeplitzMatrixWeight_square (hk:0<k)(z:Circle):
    star (toeplitzMatrixRow (A:=A) hk z)*toeplitzMatrixRow hk z=toeplitzMatrixWeight z:=by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.mul_apply,Finset.sum_eq_single (⟨0,hk⟩:Fin k)]
  · simp only [CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply,toeplitzMatrixRow_apply,if_true,
      toeplitzMatrixWeight_apply,star_smul,star_one,mul_smul_comm,smul_mul_assoc,mul_one,smul_smul]
    have he:star (circleMode (i:ℤ) z)*circleMode (j:ℤ) z=circleMode ((j:ℤ)-(i:ℤ)) z:=by
      rw [←show circleMode (-(i:ℤ)) z=star (circleMode (i:ℤ) z) by rw [circleMode_neg];rfl,sub_eq_add_neg,add_comm,circleMode_add]
      rfl
    rw [mul_comm,he]
  · intro b hb hb0
    simp [CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply,toeplitzMatrixRow_apply,hb0]
  · simp

theorem toeplitzMatrixWeight_nonneg (hk:0<k)(z:Circle):0≤toeplitzMatrixWeight (A:=A) (k:=k) z:=by
  rw [←toeplitzMatrixWeight_square hk]
  exact star_mul_self_nonneg _

theorem toeplitzMatrixWeight_integral :
    ∫ z,toeplitzMatrixWeight (A:=A) (k:=k) z ∂circleProbability=1:=by
  apply CStarMatrix.ext
  intro i j
  have hI:=continuous_integrable circleProbability _ (toeplitzMatrixWeight_continuous (A:=A) (k:=k))
  have H:matrixEntryCLM (A:=A) i j (∫z,toeplitzMatrixWeight (k:=k) z ∂circleProbability)=
      ∫z,matrixEntryCLM (A:=A) i j (toeplitzMatrixWeight (k:=k) z) ∂circleProbability:=
    ((matrixEntryCLM (A:=A) i j).integral_comp_comm hI).symm
  simp only [matrixEntryCLM_apply,toeplitzMatrixWeight_apply] at H
  rw [H,integral_smul_const,circleMode_integral,CStarMatrix.one_apply]
  by_cases hij:i=j
  · subst j;simp
  · have hh:(j:ℤ)-(i:ℤ)≠0:=by
      intro h;apply hij;apply Fin.ext;exact_mod_cast (sub_eq_zero.mp h).symm
    simp [hh,hij]

end R587
