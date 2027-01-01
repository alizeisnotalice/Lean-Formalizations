module
public import R604.ActualLemma52SingleValuedChoices
public import R604.ActualFarMarkerFinal

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadAffineColumnProject (m n:ℕ):Fin ((m+1)+n)→MvPolynomial (Fin ((m+2)+n)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd n i.castSucc))
    (fun j=>MvPolynomial.X (Fin.natAdd (m+2) j))

theorem cadAffineColumnProject_degree (m n:ℕ)(i:Fin ((m+1)+n)):
    (cadAffineColumnProject m n i).totalDegree≤1:=by
  induction i using Fin.addCases <;> simp [cadAffineColumnProject]

theorem cadAffineColumnProject_eval {m n:ℕ}(y:Ambient m)(t z:ℝ)(v:Ambient n):
    saPolynomialMap (cadAffineColumnProject m n) (concatAmbient (cadTuplePoint y ![t,z]) v)=
      concatAmbient (cadTuplePoint y ![t]) v:=by
  ext i
  induction i using Fin.addCases with
  | left i=>
    change saEval (cadAffineColumnProject m n (Fin.castAdd n i)) _=_
    simp only [cadAffineColumnProject,Fin.addCases_left,saEval,MvPolynomial.eval_X]
    change concatAmbient _ _ (Fin.castAdd n i.castSucc)=_
    simp only [concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
    change cadTuplePoint y ![t,z] i.castSucc=cadTuplePoint y ![t] i
    induction i using Fin.lastCases with
    | last =>
      rw [show (Fin.last m).castSucc=Fin.natAdd m (0:Fin 2) by rfl,
        show Fin.last m=Fin.natAdd m (0:Fin 1) by rfl,
        cadTuplePoint_suffix,cadTuplePoint_suffix]
      rfl
    | cast i =>
      rw [show i.castSucc.castSucc=Fin.castAdd 2 i by rfl,show i.castSucc=Fin.castAdd 1 i by rfl,
        cadTuplePoint_base,cadTuplePoint_base]
  | right i=>
    change saEval (cadAffineColumnProject m n (Fin.natAdd (m+1) i)) _=_
    simp [cadAffineColumnProject,saEval,concatAmbient]

theorem cadAffineColumn_linear {n:ℕ}(ell:Ambient n→ₗ[ℝ] ℝ)(v:Ambient n):
    ell v=∑i:Fin n,v i*ell (flatCoordinate i):=by
  have H:v=∑i:Fin n,v i • flatCoordinate i:=by
    ext i
    simp [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,flatCoordinate,mul_ite]
  conv_lhs=>rw [H]
  simp

def cadAffineColumnEquation (m n:ℕ)(ell:Ambient n→ₗ[ℝ] ℝ)(q:ℝ):
    MvPolynomial (Fin ((m+2)+n)) ℝ:=
  MvPolynomial.X (Fin.castAdd n (Fin.last (m+1))) -
    (MvPolynomial.C q + ∑i:Fin n,MvPolynomial.C (ell (flatCoordinate i))*MvPolynomial.X (Fin.natAdd (m+2) i))

theorem cadAffineColumnEquation_degree (m n:ℕ)(ell:Ambient n→ₗ[ℝ] ℝ)(q:ℝ):
    (cadAffineColumnEquation m n ell q).totalDegree≤1:=by
  unfold cadAffineColumnEquation
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro i hi
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem cadAffineColumnEquation_eval {m n:ℕ}(ell:Ambient n→ₗ[ℝ] ℝ)(q:ℝ)(y:Ambient m)(t z:ℝ)(v:Ambient n):
    saEval (cadAffineColumnEquation m n ell q) (concatAmbient (cadTuplePoint y ![t,z]) v)=z-(ell v+q):=by
  rw [cadAffineColumn_linear ell v]
  simp only [cadAffineColumnEquation,saEval,map_sub,map_add,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
  rw [show Fin.last (m+1)=Fin.natAdd m (1:Fin 2) by rfl]
  have hZ:concatAmbient (cadTuplePoint y ![t,z]) v (Fin.castAdd n (Fin.natAdd m (1:Fin 2)))=z:=by
    simp only [concatAmbient,PiLp.toLp_apply,Fin.addCases_left]

    change cadTuplePoint y ![t,z] (Fin.natAdd m (1:Fin 2))=z
    rw [cadTuplePoint_suffix]
    rfl
  rw [hZ]
  congr 1
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
  congr 1
  simp [concatAmbient]

end
end R604
