module
public import R587.ActualToeplitzMeasurableNorm
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder ENNReal
open CStarMatrix
set_option maxHeartbeats 1000000
variable {A X:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [TopologicalSpace X][CompactSpace X][MeasurableSpace X][BorelSpace X]
variable (μ:Measure X)[IsProbabilityMeasure μ]

theorem positiveCompression_norm_measurable (Q:C(X,A))(F:X→A)(hQ:∀x,0≤Q x)(hQ1:∫x,Q x ∂μ=1)
    (hComm:∀x,Commute (Q x) (F x)){C:ℝ}(hC:0≤C)(hF:AEStronglyMeasurable F μ)
    (hB:∀ᵐx∂μ,‖F x‖≤C): ‖∫x,Q x*F x ∂μ‖≤C:=by
  let T:=∫x,Q x*F x ∂μ
  let G:=fun x=>star (F x)*Q x
  let H:=fun x=>star (F x)*Q x*F x
  have hQt:MemLp Q ∞ μ:=Q.continuous.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) _
  have hQint:Integrable Q μ:=continuous_integrable μ _ Q.continuous
  have hFt:MemLp F ∞ μ:=memLp_top_of_bound hF C hB
  have hFint:Integrable F μ:=Integrable.of_bound hF C hB
  have hTi:Integrable (fun x=>Q x*F x) μ:=hQint.mul_of_top_left hFt
  have hStar:Integrable (fun x=>star (F x)) μ:=(starL' ℝ : A≃L[ℝ]A).toContinuousLinearMap.integrable_comp hFint
  have hGi:Integrable G μ:=hStar.mul_of_top_left hQt
  have hHi:Integrable H μ:=hGi.mul_of_top_left hFt
  have hG:∫x,G x ∂μ=star T:=by
    unfold G T
    simp_rw [←show ∀x,star (Q x*F x)=star (F x)*Q x from
      fun x=>by rw [star_mul,show star (Q x)=Q x from (hQ x).isSelfAdjoint]]
    let L:A→L[ℝ]A:=(starL' ℝ : A≃L[ℝ]A).toContinuousLinearMap
    exact L.integral_comp_comm hTi
  have hPos:0≤∫x,star (F x-T)*Q x*(F x-T) ∂μ:=
    integral_nonneg (fun x=>star_left_conjugate_nonneg (hQ x) (F x-T))
  have hExpand:∀x,star (F x-T)*Q x*(F x-T)=
      H x-G x*T-star T*(Q x*F x)+star T*Q x*T:=by
    intro x;unfold H G;rw [star_sub];noncomm_ring
  simp_rw [hExpand] at hPos
  have hI₁:Integrable (fun x=>H x-G x*T-star T*(Q x*F x)) μ :=
    (hHi.sub (hGi.mul_const _)).sub (hTi.const_mul _)
  have hI₂:Integrable (fun x=>H x-G x*T) μ :=hHi.sub (hGi.mul_const _)
  have hI₃:Integrable (fun x=>star T*Q x) μ:=hQint.const_mul _
  rw [integral_add hI₁ (hI₃.mul_const _),integral_sub hI₂ (hTi.const_mul _),
    integral_sub hHi (hGi.mul_const _),integral_mul_const_of_integrable hGi,hG,
    integral_const_mul_of_integrable hTi,integral_mul_const_of_integrable hI₃,
    integral_const_mul_of_integrable hQint,hQ1,mul_one] at hPos
  change 0 ≤ (∫x,H x ∂μ)-star T*T-star T*T+star T*T at hPos
  have hT:star T*T≤∫x,H x ∂μ:=by
    apply sub_nonneg.mp
    convert hPos using 1 <;> abel
  have hBound:∀ᵐx∂μ,H x≤C^2•Q x:=by
    filter_upwards [hB] with x hFx
    have hFF:star (F x)*F x≤(C^2:ℝ)•(1:A):=by
      have h:= (IsSelfAdjoint.star_mul_self (F x)).le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one,CStarRing.norm_star_mul_self] at h
      exact h.trans (smul_le_smul_of_nonneg_right (by nlinarith [hFx,norm_nonneg (F x)]) zero_le_one)
    have hCo:Commute (Q x) (star (F x)):=by
      have HH:Commute (star (Q x)) (star (F x)):=(hComm x).star_star
      rwa [show star (Q x)=Q x from (hQ x).isSelfAdjoint] at HH
    have hCo':Commute (Q x) (star (F x)*F x):=hCo.mul_right (hComm x)
    have hSub:0≤(C^2:ℝ)•(1:A)-star (F x)*F x:=sub_nonneg.mpr hFF
    have hComm':Commute (Q x) ((C^2:ℝ)•(1:A)-star (F x)*F x):=
      ((Commute.one_right (Q x)).smul_right _).sub_right hCo'
    have H' := Commute.mul_nonneg (hQ x) hSub hComm'
    rw [mul_sub,mul_smul_comm,mul_one] at H'
    apply sub_nonneg.mp
    convert H' using 1
    unfold H
    rw [←mul_assoc,←hCo.eq]
  have hUpper:∫x,H x ∂μ≤C^2•(1:A):=by
    have h:=integral_mono_ae hHi (hQint.smul (C^2:ℝ)) hBound
    change (∫x,H x ∂μ)≤∫x,(C^2:ℝ)•Q x ∂μ at h
    rw [integral_smul,hQ1] at h
    exact h
  have hN:=CStarAlgebra.norm_le_norm_of_le_of_nonneg (hT.trans hUpper) (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hN
  have h1:‖(1:A)‖≤1:=CStarRing.norm_coe_unitary_le_one (1:unitary A)
  have hn:‖T‖*‖T‖≤C^2:=(hN.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg C)]))
  nlinarith [norm_nonneg T]

variable {k:ℕ}

theorem measurableToeplitz_infinity_contraction (hk:0<k)(f:Circle→A){C:ℝ}(hC:0≤C)
    (hf:AEStronglyMeasurable f circleProbability)(hB:∀ᵐz∂circleProbability,‖f z‖≤C):
    ‖measurableToeplitz (k:=k) f‖≤C:=by
  let Q:C(Circle,CStarMatrix (Fin k) (Fin k) A):=⟨toeplitzMatrixWeight,toeplitzMatrixWeight_continuous⟩
  let F:=fun z=>matrixDiag (k:=k) (f z)
  have hF:AEStronglyMeasurable F circleProbability:=matrixDiag_continuous.comp_aestronglyMeasurable hf
  have hF':∀ᵐz∂circleProbability,‖F z‖≤C:=hB.mono fun z hz=>(matrixDiag_norm (k:=k) _).trans hz
  have h:=positiveCompression_norm_measurable circleProbability Q F (toeplitzMatrixWeight_nonneg hk)
    toeplitzMatrixWeight_integral (fun z=>toeplitzMatrixWeight_commute z (f z)) hC hF hF'
  have hQ:Integrable Q circleProbability:=continuous_integrable circleProbability _ Q.continuous
  have hI:Integrable (fun z=>Q z*F z) circleProbability:=
    hQ.mul_of_top_left (memLp_top_of_bound hF C hF')
  have he:measurableToeplitz f=∫z,Q z*F z ∂circleProbability:=by
    apply CStarMatrix.ext
    intro i j
    have H:=((matrixEntryCLM (A:=A) i j).integral_comp_comm hI).symm
    simp only [matrixEntryCLM_apply] at H
    rw [H]
    change (∫ z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability)=_
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      dsimp [Q,F]
      rw [CStarMatrix.mul_apply,Finset.sum_eq_single j]
      · simp [matrixDiag_apply,toeplitzMatrixWeight_apply,smul_mul_assoc]
      · intro b hb hbj;simp [matrixDiag_apply,hbj]
      · simp
  rw [he]
  exact h

end R587
