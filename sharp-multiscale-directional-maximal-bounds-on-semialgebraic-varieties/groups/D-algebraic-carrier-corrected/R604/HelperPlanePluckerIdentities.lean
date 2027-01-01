module
public import R604.HelperPlanePluckerReconstruction
public import Mathlib.LinearAlgebra.Matrix.Adjugate
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem actualPlucker_replace_general {n d:ℕ}(b:Fin d→Fin n)(J:Matrix (Fin n) (Fin d) ℝ)
    (i:Fin n)(j:Fin d):
    actualPlucker J (Function.update b j i)=(J*(J.submatrix b id).adjugate) i j:=by
  let A:=J.submatrix b id
  have he:J.submatrix (Function.update b j i) id=A.updateRow j (J i):=by
    ext l m
    by_cases h:l=j
    · subst l;rw [Matrix.updateRow_self];simp
    · rw [Matrix.updateRow_ne h];simp [A,h]
  unfold actualPlucker
  rw [he,←Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,←Matrix.adjugate_transpose]
  simp [A,Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]

theorem pluckerChartMatrix_scaled {n d:ℕ}(b:Fin d↪Fin n)(J:Matrix (Fin n) (Fin d) ℝ)(r:ℝ):
    pluckerChartMatrix b (r•actualPluckerVector J)=r•(J*(J.submatrix b id).adjugate):=by
  ext i j
  change r*actualPluckerVector J (pluckerIndex n d (Function.update b j i))=_
  rw [actualPluckerVector_coord,actualPlucker_replace_general]
  rfl

theorem actualPlucker_scaled_identity {n d:ℕ}(hd:0<d)(b:Fin d↪Fin n)
    (J:Matrix (Fin n) (Fin d) ℝ)(r:ℝ)(t:Fin d→Fin n):
    actualPlucker (pluckerChartMatrix b (r•actualPluckerVector J)) t =
      (r•actualPluckerVector J) (pluckerIndex n d t)*
      ((r•actualPluckerVector J) (pluckerIndex n d b))^(d-1):=by
  rw [pluckerChartMatrix_scaled]
  unfold actualPlucker
  have hM:(r•(J*(J.submatrix b id).adjugate)).submatrix t id=
      r•((J.submatrix t id)*(J.submatrix b id).adjugate):=by
    ext i j; simp [Matrix.mul_apply]
  rw [hM,Matrix.det_smul,Matrix.det_mul,Matrix.det_adjugate,Fintype.card_fin]
  simp only [PiLp.smul_apply,smul_eq_mul,actualPluckerVector_coord,actualPlucker]
  have hPow:r^d=r^(d-1)*r:=by nth_rw 1 [show d=d-1+1 by omega]; rw [pow_succ]
  rw [mul_pow,hPow]
  ring

def pluckerScaledIdentityPolynomial {n d:ℕ}(b:Fin d↪Fin n)(t:Fin d→Fin n):
    MvPolynomial (Fin (pluckerCount n d)) ℝ:=
  ((pluckerChartPolynomials b).submatrix t id).det -
    X (pluckerIndex n d t)*(X (pluckerIndex n d b))^(d-1)

theorem pluckerScaledIdentityPolynomial_eval {n d:ℕ}(b:Fin d↪Fin n)(t:Fin d→Fin n)
    (q:Ambient (pluckerCount n d)):
    saEval (pluckerScaledIdentityPolynomial b t) q=
      actualPlucker (pluckerChartMatrix b q) t-q (pluckerIndex n d t)*(q (pluckerIndex n d b))^(d-1):=by
  unfold pluckerScaledIdentityPolynomial saEval actualPlucker
  rw [map_sub,map_mul,map_pow,eval_X,eval_X,RingHom.map_det]
  congr 2
  ext i j
  simp [pluckerChartPolynomials,pluckerChartMatrix]

theorem actual_zariski_plucker_reconstruction {n d k:ℕ}(hd:0<d)(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (b:Fin d↪Fin n){q:Ambient (pluckerCount n d)}
    (hq:q∈actualSlopeProjectiveZariski e s)(hP:q (pluckerIndex n d b)=1):
    q=actualPluckerVector (pluckerChartMatrix b q):=by
  unfold actualSlopeProjectiveZariski at hq
  rw [actualProjectiveZariskiCone_eq (actualSlopePluckerCone_cone e s)] at hq
  ext l
  let t:Fin d→Fin n:=(pluckerIndex n d).symm l
  have hL:pluckerIndex n d t=l:=Equiv.apply_symm_apply _ _
  have H:=hq (pluckerScaledIdentityPolynomial b t) (by
    rintro _ ⟨z,hz,r,rfl⟩
    rw [pluckerScaledIdentityPolynomial_eval,actualPlucker_scaled_identity hd b]
    exact sub_self _)
  rw [pluckerScaledIdentityPolynomial_eval,hP,one_pow,mul_one,hL] at H
  rw [←hL,actualPluckerVector_coord]
  rw [hL]
  exact (sub_eq_zero.mp H).symm

end
end R604
