module
public import R604.PublicPaperVocabulary
public import R604.ActualPlaneLowerLift
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def slopePolynomialMatrix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    Matrix (Fin n) (Fin d) (MvPolynomial (Fin k) ℝ):=
  fun i j=>if i=e j then 1 else if h:∃l:Fin k,s l=(j,i) then X (Classical.choose h) else 0

theorem slopePolynomialMatrix_eval {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (z:Ambient k)(i:Fin n)(j:Fin d):
    saEval (slopePolynomialMatrix e s i j) z=actualSlopeMatrix e s z i j:=by
  unfold slopePolynomialMatrix actualSlopeMatrix
  split
  · simp [saEval]
  · split <;> simp [saEval]

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlucker

def actualSlopePluckerPolynomial {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (b:Fin d→Fin n):MvPolynomial (Fin k) ℝ:=
  ((slopePolynomialMatrix e s).submatrix b id).det

theorem actualSlopePluckerPolynomial_eval {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (z:Ambient k)(b:Fin d→Fin n):
    saEval (actualSlopePluckerPolynomial e s b) z=actualPlucker (actualSlopeMatrix e s z) b:=by
  unfold actualSlopePluckerPolynomial actualPlucker
  change (MvPolynomial.eval (fun i=>z i)) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact slopePolynomialMatrix_eval e s z (b i) j

theorem actualSlopePlucker_pivot {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i)(z:Ambient k):
    actualPlucker (actualSlopeMatrix e s z) e=1:=by
  unfold actualPlucker
  rw [actualSlopeMatrix_pivot e s hs z,Matrix.det_one]

theorem actualPlucker_replace_row {n d:ℕ}(e:Fin d↪Fin n)(J:Matrix (Fin n) (Fin d) ℝ)
    (hJ:J.submatrix e id=1)(i:Fin n)(j:Fin d):
    actualPlucker J (Function.update e j i)=J i j:=by
  have he: J.submatrix (Function.update e j i) id =
    (1:Matrix (Fin d) (Fin d) ℝ).updateRow j (J i):=by
    ext l m
    by_cases h:l=j
    · subst l; rw [Matrix.updateRow_self]; simp
    · have H:=congrFun (congrFun hJ l) m
      rw [Matrix.updateRow_ne h]; simpa [h] using H
  unfold actualPlucker
  rw [he]
  have hsum: (∑ q:Fin d, (J i q) • (1:Matrix (Fin d) (Fin d) ℝ) q)=J i:=by
    funext m
    simp [Matrix.one_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _=((1:Matrix (Fin d) (Fin d) ℝ).updateRow j (∑ q:Fin d, (J i q) • (1:Matrix (Fin d) (Fin d) ℝ) q)).det := congrArg (fun u => ((1:Matrix (Fin d) (Fin d) ℝ).updateRow j u).det) hsum.symm
    _=J i j := by rw [Matrix.det_updateRow_sum,Matrix.det_one]; simp

theorem actualSlopePlucker_rational_inverse {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i)(z:Ambient k)(r:ℝ)(hr:r≠0)(l:Fin k):
    (r*actualPlucker (actualSlopeMatrix e s z) (Function.update e (s l).1 (s l).2)) /
      (r*actualPlucker (actualSlopeMatrix e s z) e)=z l:=by
  rw [actualSlopePlucker_pivot e s hs z,actualPlucker_replace_row e _ (actualSlopeMatrix_pivot e s hs z),
    actualSlopeMatrix_coord e s hs z]
  field_simp

end
end R604
