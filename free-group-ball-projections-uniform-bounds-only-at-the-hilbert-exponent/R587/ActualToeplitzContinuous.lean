module
public import R587.ActualToeplitzMatrixRowNorm
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder BigOperators
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def toeplitzMatrix (f:C(Circle,A)):CStarMatrix (Fin k) (Fin k) A:=
  ∫z,toeplitzMatrixWeight z*matrixDiag (f z) ∂circleProbability

theorem toeplitzMatrix_integrand_cont (f:C(Circle,A)):Continuous
    (fun z=>toeplitzMatrixWeight (k:=k) z*matrixDiag (f z)):=
  toeplitzMatrixWeight_continuous.mul (matrixDiag_continuous.comp f.continuous)

theorem toeplitzMatrix_apply (f:C(Circle,A))(i j:Fin k):
    toeplitzMatrix f i j=∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability:=by
  unfold toeplitzMatrix
  have H:=((matrixEntryCLM (A:=A) i j).integral_comp_comm
      (continuous_integrable circleProbability _ (toeplitzMatrix_integrand_cont (k:=k) f))).symm
  simp only [matrixEntryCLM_apply] at H
  rw [H]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    dsimp only
    rw [CStarMatrix.mul_apply,Finset.sum_eq_single j]
    · simp [matrixDiag_apply,toeplitzMatrixWeight_apply,smul_mul_assoc]
    · intro b hb hbj;simp [matrixDiag_apply,hbj]
    · simp

theorem toeplitzMatrix_norm (hk:0<k)(f:C(Circle,A)):‖toeplitzMatrix (k:=k) f‖≤‖f‖:=by
  let Q:C(Circle,CStarMatrix (Fin k) (Fin k) A):=⟨toeplitzMatrixWeight,toeplitzMatrixWeight_continuous⟩
  let F:C(Circle,CStarMatrix (Fin k) (Fin k) A):=⟨fun z=>matrixDiag (f z),matrixDiag_continuous.comp f.continuous⟩
  exact positiveCompression_norm circleProbability Q F (toeplitzMatrixWeight_nonneg hk)
    toeplitzMatrixWeight_integral (fun z=>toeplitzMatrixWeight_commute z (f z)) (norm_nonneg _)
    (fun z=>(matrixDiag_norm (k:=k) (f z)).trans (f.norm_coe_le_norm z))

def toeplitzMatrixLM (k:ℕ):C(Circle,A)→ₗ[ℂ]CStarMatrix (Fin k) (Fin k) A where
  toFun:=toeplitzMatrix
  map_add' f g:=by
    apply CStarMatrix.ext;intro i j
    simp only [toeplitzMatrix_apply,ContinuousMap.add_apply,CStarMatrix.add_apply,smul_add]
    exact integral_add (continuous_integrable circleProbability _ ((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul f.continuous))
      (continuous_integrable circleProbability _ ((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul g.continuous))
  map_smul' a f:=by
    apply CStarMatrix.ext;intro i j
    simp only [toeplitzMatrix_apply,ContinuousMap.smul_apply,CStarMatrix.smul_apply,RingHom.id_apply,smul_comm (circleMode ((j:ℤ)-(i:ℤ)) _) a]
    exact integral_smul a _

def toeplitzMatrixCLM (hk:0<k):C(Circle,A)→L[ℂ]CStarMatrix (Fin k) (Fin k) A:=
  (toeplitzMatrixLM k).mkContinuous 1 (fun f=>by change ‖toeplitzMatrix (k:=k) f‖≤1*‖f‖;rw [one_mul];exact toeplitzMatrix_norm hk f)

theorem toeplitzMatrixCLM_apply (hk:0<k)(f:C(Circle,A)):toeplitzMatrixCLM hk f=toeplitzMatrix f:=rfl

def toeplitzAdjointMap (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A):C(Circle,A) where
  toFun:=toeplitzAdjointValue hk Y
  continuous_toFun:=by
    change Continuous (fun z:Circle=>toeplitzAdjointValue hk Y z)
    simp_rw [toeplitzAdjointValue_formula]
    apply Continuous.const_smul
    exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
      (circleMode ((i:ℤ)-(j:ℤ))).continuous.smul continuous_const

theorem toeplitzAdjointMap_norm (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A):
    ‖toeplitzAdjointMap hk Y‖≤‖Y‖:=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (toeplitzAdjointValue_norm hk Y)

def toeplitzAdjointLM (hk:0<k):CStarMatrix (Fin k) (Fin k) A→ₗ[ℂ]C(Circle,A) where
  toFun:=toeplitzAdjointMap hk
  map_add' Y Z:=by
    ext z
    change toeplitzAdjointValue hk (Y+Z) z=toeplitzAdjointValue hk Y z+toeplitzAdjointValue hk Z z
    simp only [toeplitzAdjointValue_formula,CStarMatrix.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a Y:=by
    ext z
    change toeplitzAdjointValue hk (a•Y) z=a•toeplitzAdjointValue hk Y z
    simp only [toeplitzAdjointValue_formula,CStarMatrix.smul_apply,smul_comm (circleMode _ _) a,←Finset.smul_sum]
    rw [smul_comm (k:ℝ)⁻¹ a]

def toeplitzAdjointCLM (hk:0<k):CStarMatrix (Fin k) (Fin k) A→L[ℂ]C(Circle,A):=
  (toeplitzAdjointLM hk).mkContinuous 1 (fun Y=>by change ‖toeplitzAdjointMap hk Y‖≤1*‖Y‖;rw [one_mul];exact toeplitzAdjointMap_norm hk Y)

theorem toeplitzAdjointCLM_apply (hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A):
    toeplitzAdjointCLM hk Y=toeplitzAdjointMap hk Y:=rfl

theorem toeplitz_trace_adjoint (τ:ComplexTracialState A)(hk:0<k)(f:C(Circle,A))(Y:CStarMatrix (Fin k) (Fin k) A):
    (matrixTracialState τ hk).complexTrace (toeplitzMatrixCLM hk f*Y)=
      (continuousTracialState circleProbability τ).complexTrace (f*toeplitzAdjointCLM hk Y):=by
  change matrixComplexTrace τ k (toeplitzMatrixCLM hk f*Y)=continuousTrace circleProbability τ (f*toeplitzAdjointCLM hk Y)
  rw [toeplitzMatrixCLM_apply,toeplitzAdjointCLM_apply,matrixComplexTrace_apply,continuousTrace_apply]
  simp only [CStarMatrix.mul_apply,map_sum,toeplitzMatrix_apply,ContinuousMap.mul_apply]
  have hInt:∀i j:Fin k,Integrable (fun z=>circleMode ((j:ℤ)-(i:ℤ)) z•f z) circleProbability:=
    fun i j=>continuous_integrable circleProbability _ ((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul f.continuous)
  simp_rw [←integral_mul_const_of_integrable (hInt _ _)]
  have hJ:∀i j:Fin k,Integrable (fun z=>(circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) circleProbability:=
    fun i j=>continuous_integrable circleProbability _ (((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul f.continuous).mul continuous_const)
  simp_rw [←τ.complexTrace.integral_comp_comm (hJ _ _)]
  have hK:∀i j:Fin k,Integrable (fun z=>τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i)) circleProbability:=
    fun i j=>τ.complexTrace.continuous.comp (((circleMode ((j:ℤ)-(i:ℤ))).continuous.smul f.continuous).mul continuous_const) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSwap:∀i:Fin k, (∑ j:Fin k,∫ z,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) ∂circleProbability)=
      ∫ z,∑ j:Fin k,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) ∂circleProbability:=fun i=>
    (integral_finsetSum Finset.univ (fun j _=>hK i j)).symm
  simp_rw [hSwap]
  have hSumI:∀i:Fin k,Integrable (fun z=>∑ j:Fin k,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i)) circleProbability:=
    fun i=>integrable_finsetSum _ fun j hj=>hK i j
  have hSwap₂:(∑ i:Fin k,∫ z,∑ j:Fin k,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) ∂circleProbability)=
      ∫ z,∑ i:Fin k,∑ j:Fin k,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) ∂circleProbability:=
    (integral_finsetSum Finset.univ (fun i _=>hSumI i)).symm
  rw [hSwap₂,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    change (k:ℂ)⁻¹* (∑ i:Fin k,∑ j:Fin k,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i)) =
      τ.complexTrace (f z*toeplitzAdjointValue hk Y z)
    rw [toeplitzAdjointValue_formula,mul_smul_comm]
    have hS:∀(r:ℝ)(a:A),τ.complexTrace (r•a)=r•τ.complexTrace a:=fun r a=>τ.complexTrace.toLinearMap.map_smul_of_tower r a
    rw [hS]
    have he:τ.complexTrace (f z*∑ i:Fin k,∑ j:Fin k,circleMode ((i:ℤ)-(j:ℤ)) z•Y i j)=
        ∑ i:Fin k,∑ j:Fin k,τ.complexTrace ((circleMode ((i:ℤ)-(j:ℤ)) z•f z)*Y i j):=by
      simp only [Finset.mul_sum,map_sum,mul_smul_comm,smul_mul_assoc]
    rw [he,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    congr 1
    rw [Finset.sum_comm]

/-- Exact Lᵖ contraction of actual Fourier Toeplitz compression, for
continuous operator-valued data and arbitrary finite p>1. -/
theorem actual_continuous_toeplitz_contraction (τ:ComplexTracialState A)(hk:0<k)(f:C(Circle,A)){p:ℝ}(hp:1<p):
    freeTracialNorm (matrixTracialState τ hk).realTrace (toeplitzMatrix f) p≤
      (∫z,freeMoment τ.realTrace (star (f z)*f z) (p/2) ∂circleProbability)^(1/p):=by
  have H:=actual_tracial_map_contraction (continuousTracialState circleProbability τ) (matrixTracialState τ hk)
    (toeplitzMatrixCLM hk) (toeplitzAdjointCLM hk) (fun g=>toeplitzMatrix_norm hk g)
    (toeplitzAdjointMap_norm hk) (toeplitz_trace_adjoint τ hk) f hp
  rw [toeplitzMatrixCLM_apply] at H
  unfold freeTracialNorm at H
  rw [continuousTrace_pmoment circleProbability τ f (by linarith)] at H
  exact H

end R587
