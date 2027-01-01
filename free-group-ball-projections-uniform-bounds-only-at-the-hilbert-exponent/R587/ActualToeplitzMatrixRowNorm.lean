module
public import R587.ActualToeplitzMatrixGeometry
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def matrixZeroCorner (hk:0<k):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (fun i j=>if i=(⟨0,hk⟩:Fin k) ∧ j=(⟨0,hk⟩:Fin k) then 1 else 0)

theorem matrixZeroCorner_apply (hk:0<k)(i j:Fin k):
    matrixZeroCorner (A:=A) hk i j=if i=(⟨0,hk⟩:Fin k) ∧ j=(⟨0,hk⟩:Fin k) then 1 else 0:=rfl

theorem matrixZeroCorner_proj (hk:0<k):IsStarProjection (matrixZeroCorner (A:=A) hk):=by
  constructor
  · apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.mul_apply,Finset.sum_eq_single (⟨0,hk⟩:Fin k)]
    · simp only [matrixZeroCorner_apply,and_true,true_and]
      by_cases hi:i=(⟨0,hk⟩:Fin k) <;> by_cases hj:j=(⟨0,hk⟩:Fin k) <;> simp [hi,hj]
    · intro b hb hb0
      simp [matrixZeroCorner_apply,hb0]
    · simp
  · apply CStarMatrix.ext
    intro i j
    simp only [star_eq_conjTranspose,conjTranspose_apply,matrixZeroCorner_apply]
    by_cases hi:i=(⟨0,hk⟩:Fin k) <;> by_cases hj:j=(⟨0,hk⟩:Fin k) <;> simp [hi,hj]

theorem toeplitzMatrixRow_rowSquare (hk:0<k)(z:Circle):
    toeplitzMatrixRow (A:=A) hk z*star (toeplitzMatrixRow hk z)=(k:ℝ)•matrixZeroCorner hk:=by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.mul_apply,CStarMatrix.smul_apply]
  simp only [star_eq_conjTranspose,conjTranspose_apply,toeplitzMatrixRow_apply,matrixZeroCorner_apply]
  by_cases hi:i=(⟨0,hk⟩:Fin k) <;> by_cases hj:j=(⟨0,hk⟩:Fin k) <;> simp only [hi,hj,true_and,false_and,and_false,ite_true,ite_false,star_zero,zero_mul,mul_zero,Finset.sum_const_zero,smul_zero]
  have H:∀b:Fin k,(circleMode (b:ℤ) z•(1:A))*star (circleMode (b:ℤ) z•(1:A))=1:=by
    intro b
    rw [star_smul,star_one,mul_smul_comm,smul_mul_assoc,mul_one,smul_smul]
    have he:star (circleMode (b:ℤ) z)*circleMode (b:ℤ) z=1:=by
      rw [←show circleMode (-(b:ℤ)) z=star (circleMode (b:ℤ) z) by rw [circleMode_neg];rfl]
      rw [←show (circleMode (-(b:ℤ))*circleMode (b:ℤ)) z=circleMode (-(b:ℤ)) z*circleMode (b:ℤ) z from rfl,
        ←circleMode_add,neg_add_cancel,circleMode_zero]
      rfl
    rw [he,one_smul]
  simp_rw [H]
  simp [nsmul_eq_mul,Algebra.smul_def]

theorem toeplitzMatrixRow_norm (hk:0<k)(z:Circle):
    ‖toeplitzMatrixRow (A:=A) hk z‖^2≤(k:ℝ):=by
  have h:=norm_smul (k:ℂ) (matrixZeroCorner (A:=A) hk)
  change ‖(k:ℝ)•matrixZeroCorner (A:=A) hk‖=_ at h
  have he:‖toeplitzMatrixRow (A:=A) hk z*star (toeplitzMatrixRow hk z)‖=‖toeplitzMatrixRow (A:=A) hk z‖*‖toeplitzMatrixRow (A:=A) hk z‖:=by
    simpa only [star_star,norm_star] using (CStarRing.norm_star_mul_self (x:=star (toeplitzMatrixRow (A:=A) hk z)))
  rw [←toeplitzMatrixRow_rowSquare hk z,he,Complex.norm_natCast] at h
  rw [pow_two,h]
  simpa using mul_le_mul_of_nonneg_left (matrixZeroCorner_proj (A:=A) hk).norm_le (Nat.cast_nonneg k)

def toeplitzAdjointValue (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A)(z:Circle):A:=
  (k:ℝ)⁻¹ • ((toeplitzMatrixRow hk z*Y*star (toeplitzMatrixRow hk z) : CStarMatrix (Fin k) (Fin k) A) ⟨0,hk⟩ ⟨0,hk⟩)

theorem toeplitzAdjointValue_norm (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A)(z:Circle):
    ‖toeplitzAdjointValue hk Y z‖≤‖Y‖:=by
  unfold toeplitzAdjointValue
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(k:ℝ)⁻¹)]
  have H:‖toeplitzMatrixRow hk z*Y*star (toeplitzMatrixRow hk z)‖≤(k:ℝ)*‖Y‖:=by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    calc
      _≤‖toeplitzMatrixRow hk z‖*‖Y‖*‖toeplitzMatrixRow hk z‖:=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _=‖toeplitzMatrixRow hk z‖^2*‖Y‖:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (toeplitzMatrixRow_norm (A:=A) hk z) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (norm_entry_le_norm.trans H) (inv_nonneg.mpr (Nat.cast_nonneg k))).trans (by
    rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hk.ne'),one_mul])

theorem toeplitzAdjointValue_formula (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A)(z:Circle):
    toeplitzAdjointValue hk Y z=(k:ℝ)⁻¹ • ∑ i:Fin k,∑ j:Fin k,circleMode ((i:ℤ)-(j:ℤ)) z•Y i j:=by
  unfold toeplitzAdjointValue
  congr 1
  simp only [CStarMatrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,toeplitzMatrixRow_apply,ite_true,
    star_smul,star_one,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul]
  have he:star (circleMode (j:ℤ) z)*circleMode (i:ℤ) z=circleMode ((i:ℤ)-(j:ℤ)) z:=by
    rw [←show circleMode (-(j:ℤ)) z=star (circleMode (j:ℤ) z) by rw [circleMode_neg];rfl,sub_eq_add_neg,add_comm,circleMode_add]
    rfl
  rw [he]

end R587
