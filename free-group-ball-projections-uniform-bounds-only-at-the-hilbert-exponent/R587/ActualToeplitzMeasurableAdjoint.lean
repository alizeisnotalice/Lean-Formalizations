module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzAllEndpoints
public import R587.ActualTracialNormCore
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder BigOperators
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
set_option maxHeartbeats 1000000

-- R587.measurableToeplitz is defined in the literal public mathematical vocabulary.

theorem measurableToeplitz_trace_adjoint (τ:ComplexTracialState A)(hk:0<k)
    (f:Circle→A)(hf:Integrable f circleProbability)(Y:CStarMatrix (Fin k) (Fin k) A):
    (matrixTracialState τ hk).complexTrace (measurableToeplitz f*Y)=
      ∫ z,τ.complexTrace (f z*toeplitzAdjointValue hk Y z) ∂circleProbability:=by
  change matrixComplexTrace τ k (measurableToeplitz f*Y)=_
  rw [matrixComplexTrace_apply]
  simp only [CStarMatrix.mul_apply,map_sum]
  change (k:ℂ)⁻¹*(∑ i:Fin k,∑ j:Fin k,τ.complexTrace ((∫ z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability)*Y j i))=_
  have hInt:∀i j:Fin k,Integrable (fun z=>circleMode ((j:ℤ)-(i:ℤ)) z•f z) circleProbability:=by
    intro i j
    apply Integrable.bdd_smul hf 1 (circleMode _).continuous.aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]
  simp_rw [←integral_mul_const_of_integrable (hInt _ _)]
  have hJ:∀i j:Fin k,Integrable (fun z=>(circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) circleProbability:=
    fun i j=>(hInt i j).mul_const _
  simp_rw [←τ.complexTrace.integral_comp_comm (hJ _ _)]
  have hK:∀i j:Fin k,Integrable (fun z=>τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i)) circleProbability:=
    fun i j=>τ.complexTrace.integrable_comp (hJ i j)
  have hSwap:∀i:Fin k,(∑ j:Fin k,∫ z,τ.complexTrace ((circleMode ((j:ℤ)-(i:ℤ)) z•f z)*Y j i) ∂circleProbability)=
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

theorem toeplitz_adjoint_tracial_Lp (τ:ComplexTracialState A)(hk:0<k)(Y:CStarMatrix (Fin k) (Fin k) A)
    {p:ℝ}(hp:1<p):
    (∫z,(freeTracialNorm τ.realTrace (toeplitzAdjointValue hk Y z) p)^p ∂circleProbability)^(1/p)
      ≤freeTracialNorm (matrixTracialState τ hk).realTrace Y p:=by
  let ρ:=continuousTracialState circleProbability τ
  let σ:=matrixTracialState τ hk
  have H:=actual_tracial_map_contraction σ ρ (toeplitzAdjointCLM hk) (toeplitzMatrixCLM hk)
    (toeplitzAdjointMap_norm hk) (fun g=>toeplitzMatrix_norm hk g)
    (fun Y f=>by rw [ρ.tracial,←toeplitz_trace_adjoint τ hk f Y,σ.tracial]) Y hp
  unfold freeTracialNorm at H
  rw [continuousTrace_pmoment circleProbability τ _ (by linarith:0<p)] at H
  simp_rw [freeTracialNorm_pos_power τ _ (by linarith:0<p)]
  exact H

end R587
