module
public import R587.ActualCornerRadialElement
public import R587.ActualTracialSpectralInvariance
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Polynomial
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem actualCornerPoly_mean (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i n:ℕ):
    (actualCornerTrace τ Q hTr₀).realTrace (Polynomial.aeval (actualCornerRadial Q U t i) (cornerScalarPoly (cornerSigma t) n))=
      if n=0 then 1 else 0:=by
  cases n with
  | zero=>rw [cornerScalarPoly,map_one,(actualCornerTrace τ Q hTr₀).realTrace.normalized,if_pos rfl]
  | succ n=>
    rw [if_neg (by omega),←(actualCornerTrace τ Q hTr₀).re_eq]
    change (actualCornerComplexTraceCLM τ Q _).re=0
    rw [actualCornerComplexTraceCLM_apply,actualCorner_aeval_P,actualCornerRadial_coe,
      actual_corner_cheb_trace_zero τ F hF Q.val ht (by linarith) hQ hTr Q.idem U hU hh i n,smul_zero,Complex.zero_re]

theorem cornerSigma_nonneg {t:ℝ}(ht:0<t)(ht1:t<1):0≤cornerSigma t:=by unfold cornerSigma;exact div_nonneg ht.le (by linarith)
theorem cornerSigma_lt_one {t:ℝ}(ht:0<t)(ht1:t<1):cornerSigma t<1:=by unfold cornerSigma;exact (div_lt_iff₀ (by linarith:0<2-t)).mpr (by linarith)

theorem actualCorner_polynomial_law (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)(P:Polynomial ℝ):
    (actualCornerTrace τ Q hTr₀).realTrace (Polynomial.aeval (actualCornerRadial Q U t i) P)=
      ∫θ,P.eval (Real.cos θ) ∂cornerAngleMeasure (cornerSigma t):=by
  let σ:=cornerSigma t
  let ρ:=(actualCornerTrace τ Q hTr₀).realTrace
  let s:=actualCornerRadial Q U t i
  have hσ:=cornerSigma_nonneg ht ht1
  have hσ1:=cornerSigma_lt_one ht ht1
  have hP:=cornerScalarPoly_span_all hσ P
  change ρ (Polynomial.aeval s P)=∫θ,P.eval (Real.cos θ) ∂cornerAngleMeasure σ
  induction hP using Submodule.span_induction with
  | mem p hp=>
    obtain ⟨n,rfl⟩:=hp
    exact (actualCornerPoly_mean τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i n).trans (cornerAngleMeasure_P_mean hσ hσ1 n).symm
  | zero=>simp [ρ,RealTracialState.map_zero]
  | add p q hp hq ihp ihq=>
    rw [map_add,ρ.map_add,ihp,ihq]
    simp only [eval_add]
    rw [integral_add (cornerAngleMeasure_poly_integrable hσ hσ1 _) (cornerAngleMeasure_poly_integrable hσ hσ1 _)]
  | smul c p hp ih=>
    rw [map_smul,ρ.map_smul,ih]
    simp only [eval_smul,smul_eq_mul]
    rw [integral_const_mul]

/-- The actual continuous spectral law of the abstract free-Haar corner,
identified by polynomial approximation and a normalized positive trace.
No cyclic-model law or target-equivalent assumption. -/
theorem actual_corner_continuous_law (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)
    (f:ℝ→ℝ)(hf:Continuous f):
    (actualCornerTrace τ Q hTr₀).realTrace (cfc f (actualCornerRadial Q U t i))=
      ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma t):=by
  let σ:=cornerSigma t
  let ρ:=actualCornerTrace τ Q hTr₀
  let s:=actualCornerRadial Q U t i
  have hs:IsSelfAdjoint s:=actualCornerRadial_selfadjoint Q U t i
  have hσ:=cornerSigma_nonneg ht ht1
  have hσ1:=cornerSigma_lt_one ht ht1
  letI:=cornerAngleMeasure_probability hσ hσ1
  let R:=‖s‖+1
  have hR:∀x∈spectrum ℝ s,x∈Icc (-R) R:=by
    intro x hx
    have h:=spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at h
    change -(‖s‖+1)≤x ∧ x≤‖s‖+1
    constructor <;> linarith [h.1,h.2]
  have hCos:∀θ:ℝ,Real.cos θ∈Icc (-R) R:=by
    intro θ
    change -(‖s‖+1)≤Real.cos θ ∧ Real.cos θ≤‖s‖+1
    constructor <;> linarith [Real.neg_one_le_cos θ,Real.cos_le_one θ,norm_nonneg s]
  have hI:Integrable (fun θ=>f (Real.cos θ)) (cornerAngleMeasure σ):=by
    obtain ⟨B,hB⟩:∃B:ℝ,∀x∈Icc (-1:ℝ) 1,‖f x‖≤B:=isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    apply Integrable.of_bound ((hf.comp Real.continuous_cos).aestronglyMeasurable) B
    exact ae_of_all _ fun θ=>hB _ ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩
  change ρ.realTrace (cfc f s)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let d:=ε/2
  have hd:0<d:=by unfold d;positivity
  obtain ⟨P,hP⟩:=exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn d hd
  have hTrace:|ρ.realTrace (cfc f s)-ρ.realTrace (Polynomial.aeval s P)|≤d:=by
    rw [←ρ.realTrace.map_sub,←cfc_polynomial P s hs]
    rw [←cfc_sub f P.eval s hf.continuousOn P.continuous.continuousOn,←ρ.re_eq]
    have hNorm:‖cfc (fun x=>f x-P.eval x) s‖≤d:=by
      apply norm_cfc_le hd.le
      intro x hx
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact (hP x (hR x hx)).le
    have H:‖ρ.complexTrace (cfc (fun x=>f x-P.eval x) s)‖≤d:=by
      have H:=tracialTrace_pos_mul_bound ρ (P:=1) zero_le_one (cfc (fun x=>f x-P.eval x) s)
      rw [one_mul,ρ.realTrace.normalized,one_mul] at H
      exact H.trans hNorm
    exact (Complex.abs_re_le_norm _).trans H
  have hInt:|(∫θ,P.eval (Real.cos θ) ∂cornerAngleMeasure σ)-(∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)|≤d:=by
    rw [←integral_sub (cornerAngleMeasure_poly_integrable hσ hσ1 P) hI]
    rw [←Real.norm_eq_abs]
    have H:=norm_integral_le_of_norm_le_const (μ:=cornerAngleMeasure σ) (C:=d)
      (f:=fun θ=>P.eval (Real.cos θ)-f (Real.cos θ)) (ae_of_all _ fun θ=>by rw [Real.norm_eq_abs];exact (hP _ (hCos θ)).le)
    simpa using H
  rw [actualCorner_polynomial_law τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i P] at hTrace
  have H:=abs_sub_le (ρ.realTrace (cfc f s)) (∫θ,P.eval (Real.cos θ) ∂cornerAngleMeasure σ)
    (∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
  dsimp [d] at hTrace hInt
  linarith

end R587
