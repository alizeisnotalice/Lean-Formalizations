module
public import R587.ActualAmplifiedTraceAlgebra
public import R587.ActualPhysicalToeplitzCLM
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder ENNReal
open CStarMatrix
variable {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}

def ampScalarInj (v:EuclideanSpace ℂ (Fin k)):AmpHilbert Γ k:=
  WithLp.toLp 2 (fun i=>v i • (deltaIdentity:GroupHilbert Γ))

theorem ampScalarInj_norm (v:EuclideanSpace ℂ (Fin k)):‖ampScalarInj (Γ:=Γ) v‖=‖v‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl;intro i hi
  change ‖v i • (deltaIdentity:GroupHilbert Γ)‖^2=‖v i‖^2
  rw [norm_smul,show ‖(deltaIdentity:GroupHilbert Γ)‖=1 by simp [deltaIdentity],mul_one]

def ampScalarEval (v:AmpHilbert Γ k):EuclideanSpace ℂ (Fin k):=
  WithLp.toLp 2 (fun i=>(v i) 1)

theorem ampScalarEval_norm (v:AmpHilbert Γ k):‖ampScalarEval v‖≤‖v‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num: (2:ENNReal)≠0) (v i) 1) 2

def ampScalarMatrix (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):CStarMatrix (Fin k) (Fin k) ℂ:=
  ofMatrix (fun i j=>groupVNComplexTrace.complexTrace (X i j))

def ampScalarToEuclidean : CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ]
    (EuclideanSpace ℂ (Fin k)→L[ℂ]EuclideanSpace ℂ (Fin k)):=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans Matrix.toEuclideanCLM

theorem ampScalarToEuclidean_norm (X:CStarMatrix (Fin k) (Fin k) ℂ):
    ‖ampScalarToEuclidean X‖=‖X‖:=
  NonUnitalStarAlgHom.norm_map ampScalarToEuclidean.toStarAlgHom.toNonUnitalStarAlgHom ampScalarToEuclidean.injective X

theorem ampScalarMatrix_apply (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))
    (v:EuclideanSpace ℂ (Fin k)):
    ampScalarToEuclidean (ampScalarMatrix X) v=ampScalarEval (ampTraceHom X (ampScalarInj v)):=by
  apply PiLp.ext
  intro i
  change ((Matrix.toEuclideanCLM (n:=Fin k) (𝕜:=ℂ)) (ofMatrix.symm (ampScalarMatrix X)) v) i=_
  rw [show ((Matrix.toEuclideanCLM (n:=Fin k) (𝕜:=ℂ)) (ofMatrix.symm (ampScalarMatrix X)) v) i=
      (Matrix.mulVec (ofMatrix.symm (ampScalarMatrix X)) v.ofLp) i by
    exact congrFun (Matrix.ofLp_toEuclideanCLM _ _) i]
  change (∑j:Fin k,groupVNComplexTrace.complexTrace (X i j)*v j)=
    (ampBlock (ampEntries X) (ampScalarInj v) i) 1
  rw [ampBlock_apply]
  simp only [ampEntries]
  change _=(∑j:Fin k,(X i j:GroupOp Γ) (v j • (deltaIdentity:GroupHilbert Γ))) 1
  simp only [map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  change groupVectorTrace (X i j:GroupOp Γ)*v j=v j*((X i j:GroupOp Γ) deltaIdentity) 1
  rw [groupVectorTrace_eq_coeff,mul_comm]

theorem ampScalarMatrix_norm (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ‖ampScalarMatrix X‖≤‖X‖:=by
  rw [←ampScalarToEuclidean_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
  intro v
  rw [ampScalarMatrix_apply]
  apply (ampScalarEval_norm _).trans
  have H:‖ampTraceHom X (ampScalarInj v)‖≤‖ampTraceHom X‖*‖ampScalarInj (Γ:=Γ) v‖:=
    (ampTraceHom X).le_opNorm _
  simpa only [ampTraceHom_norm,ampScalarInj_norm] using H

end R587
