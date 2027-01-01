module
public import R587.ActualContinuousTrace
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder

variable {A X:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [TopologicalSpace X][CompactSpace X][MeasurableSpace X][BorelSpace X]
variable (μ:Measure X)[IsProbabilityMeasure μ]

theorem continuous_integrable (f:X→A)(hf:Continuous f):Integrable f μ:=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_star_continuous (f:X→A)(hf:Continuous f):
    ∫x,star (f x) ∂μ=star (∫x,f x ∂μ):=by
  let L: A→L[ℝ]A:=(starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap
  exact L.integral_comp_comm (continuous_integrable μ f hf)

/-- Exact Kadison-type estimate for the continuous positive weight
compression. It uses only actual positive weights integrating to
the identity, and the literal pointwise bound F*F≤C²1. -/
theorem positiveCompression_norm (Q F:C(X,A))(hQ:∀x,0≤Q x)(hQ1:∫x,Q x ∂μ=1)
    (hComm:∀x,Commute (Q x) (F x)){C:ℝ}(hC:0≤C)(hF:∀x,‖F x‖≤C):
    ‖∫x,Q x*F x ∂μ‖≤C:=by
  let T:=∫x,Q x*F x ∂μ
  let G:=fun x=>star (F x)*Q x
  let H:=fun x=>star (F x)*Q x*F x
  have hcQ:=Q.continuous
  have hcF:=F.continuous
  have hcT:Continuous (fun x=>Q x*F x):=hcQ.mul hcF
  have hcG:Continuous G:=hcF.star.mul hcQ
  have hcH:Continuous H:=hcG.mul hcF
  have hG:∫x,G x ∂μ=star T:=by
    unfold G T
    simp_rw [←show ∀x,star (Q x*F x)=star (F x)*Q x from
      fun x=>by rw [star_mul,show star (Q x)=Q x from (hQ x).isSelfAdjoint]]
    exact integral_star_continuous μ _ hcT
  have hPos:0≤∫x,star (F x-T)*Q x*(F x-T) ∂μ:=
    integral_nonneg (fun x=>star_left_conjugate_nonneg (hQ x) (F x-T))
  have hExpand:∀x,star (F x-T)*Q x*(F x-T)=
      H x-G x*T-star T*(Q x*F x)+star T*Q x*T:=by
    intro x;unfold H G;rw [star_sub];noncomm_ring
  simp_rw [hExpand] at hPos
  have hc₁:Continuous (fun x=>G x*T):=hcG.mul continuous_const
  have hc₂:Continuous (fun x=>star T*(Q x*F x)):=continuous_const.mul hcT
  have hc₃:Continuous (fun x=>star T*Q x*T):=(continuous_const.mul hcQ).mul continuous_const
  have hI₁:Integrable (fun x=>H x-G x*T-star T*(Q x*F x)) μ :=continuous_integrable μ _ ((hcH.sub hc₁).sub hc₂)
  have hI₂:Integrable (fun x=>H x-G x*T) μ :=continuous_integrable μ _ (hcH.sub hc₁)
  have hI₃:Integrable (fun x=>star T*Q x) μ:=continuous_integrable μ _ (continuous_const.mul hcQ)
  rw [integral_add hI₁ (continuous_integrable μ _ hc₃),
    integral_sub hI₂ (continuous_integrable μ _ hc₂),
    integral_sub (continuous_integrable μ _ hcH) (continuous_integrable μ _ hc₁),
    integral_mul_const_of_integrable (continuous_integrable μ G hcG),hG,
    integral_const_mul_of_integrable (continuous_integrable μ _ hcT),
    integral_mul_const_of_integrable hI₃,
    integral_const_mul_of_integrable (continuous_integrable μ _ hcQ),hQ1,mul_one] at hPos
  change 0 ≤ (∫x,H x ∂μ)-star T*T-star T*T+star T*T at hPos
  have hT:star T*T≤∫x,H x ∂μ:=by
    apply sub_nonneg.mp
    convert hPos using 1 <;> abel
  have hBound:∀x,H x≤C^2•Q x:=by
    intro x
    have hFF:star (F x)*F x≤(C^2:ℝ)•(1:A):=by
      have h:= (IsSelfAdjoint.star_mul_self (F x)).le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one,CStarRing.norm_star_mul_self] at h
      exact h.trans (smul_le_smul_of_nonneg_right (by nlinarith [hF x,norm_nonneg (F x)]) zero_le_one)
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
    have h:=integral_mono (continuous_integrable μ _ hcH)
      (continuous_integrable μ _ (hcQ.const_smul (C^2))) hBound
    change (∫x,H x ∂μ)≤∫x,(C^2:ℝ)•Q x ∂μ at h
    rw [integral_smul,hQ1] at h
    exact h
  have hN:=CStarAlgebra.norm_le_norm_of_le_of_nonneg (hT.trans hUpper) (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hN
  have h1:‖(1:A)‖≤1:=CStarRing.norm_coe_unitary_le_one (1:unitary A)
  have hn:‖T‖*‖T‖≤C^2:=(hN.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg C)]))
  change ‖T‖≤C
  nlinarith [norm_nonneg T]

end R587
