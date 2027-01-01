module
public import R587.ActualCornerCenteredPoly
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open Polynomial Set
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem actual_star_aeval_mem {B:Type*}[CStarAlgebra B](s:B)(hs:IsSelfAdjoint s)(P:Polynomial ℂ):
    star (Polynomial.aeval s P)∈(Polynomial.aeval (R:=ℂ) s).range:=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>rw [map_add,star_add];exact (Polynomial.aeval s).range.add_mem hp hq
  | monomial n c=>
    refine ⟨Polynomial.monomial n (star c),?_⟩
    change Polynomial.aeval s (Polynomial.monomial n (star c))=star (Polynomial.aeval s (Polynomial.monomial n c))
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,star_smul,star_pow,show star s=s from hs]

def actualCornerPolynomialStarAlgebra (Q:TracialProjection A)(s:CornerType Q)(hs:IsSelfAdjoint s):StarSubalgebra ℂ (CornerType Q) where
  toSubalgebra:=(Polynomial.aeval (R:=ℂ) s).range
  star_mem':=by
    rintro x ⟨P,rfl⟩
    exact actual_star_aeval_mem s hs P

def actualCornerRadialAlgebra (Q:TracialProjection A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ):StarSubalgebra ℂ (CornerType Q):=
  (actualCornerPolynomialStarAlgebra Q (actualCornerRadial Q U t i) (actualCornerRadial_selfadjoint Q U t i)).topologicalClosure

theorem actualCornerRadialAlgebra_mem_self (Q:TracialProjection A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ):
    actualCornerRadial Q U t i∈actualCornerRadialAlgebra Q U t i:=by
  apply StarSubalgebra.le_topologicalClosure
  exact ⟨Polynomial.X,aeval_X _⟩

theorem cornerBlockClosure_mul (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A)(t:ℝ){i j k l:ℕ}(hSep:j≠k)
    {x y:A}(hx:x∈(cornerBlockSpan Q U t i j).topologicalClosure)(hy:y∈(cornerBlockSpan Q U t k l).topologicalClosure):
    x*y∈(cornerBlockSpan Q U t i l).topologicalClosure:=by
  have hY:∀a∈cornerBlockSpan Q U t i j,a*y∈(cornerBlockSpan Q U t i l).topologicalClosure:=by
    intro a ha
    change a*y∈closure (cornerBlockSpan Q U t i l:Set A)
    have HH:y∈(fun b:A=>a*b) ⁻¹' closure (cornerBlockSpan Q U t i l:Set A):=
      closure_minimal (s:=(cornerBlockSpan Q U t k l:Set A))
        (t:=(fun b:A=>a*b) ⁻¹' closure (cornerBlockSpan Q U t i l:Set A))
        (fun b hb=>show a*b∈closure (cornerBlockSpan Q U t i l:Set A) from subset_closure (cornerBlockSpan_mul Q hQ U t hSep ha hb))
        (isClosed_closure.preimage (continuous_const.mul continuous_id)) hy
    exact HH
  have HH:x∈(fun a:A=>a*y) ⁻¹' closure (cornerBlockSpan Q U t i l:Set A):=
    closure_minimal (s:=(cornerBlockSpan Q U t i j:Set A))
      (t:=(fun a:A=>a*y) ⁻¹' closure (cornerBlockSpan Q U t i l:Set A))
      hY (isClosed_closure.preimage (continuous_id.mul continuous_const)) hx
  exact HH

theorem cornerBlockClosure_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)(hQ2:Q*Q=Q)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (i j:ℕ){x:A}(hx:x∈(cornerBlockSpan Q U t i j).topologicalClosure):
    τ.complexTrace x=0:=
  closure_minimal (fun _ hx=>cornerBlockSpan_trace_zero τ F hF Q hQ hTr hQ2 U hU hh i j hx)
    (isClosed_eq τ.complexTrace.continuous continuous_const) hx

theorem actualCornerRadialAlgebra_centered_mem (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ){X:CornerType Q}
    (hX:X∈actualCornerRadialAlgebra Q U t i)(hZ:(actualCornerTrace τ Q hTr₀).complexTrace X=0):
    (X:A)∈(cornerBlockSpan Q.val U t i i).topologicalClosure:=by
  have h:=closure_minimal (s:=(actualCornerPolynomialStarAlgebra Q (actualCornerRadial Q U t i) (actualCornerRadial_selfadjoint Q U t i):Set (CornerType Q)))
    (t:=(cornerCenteredLift τ Q) ⁻¹' closure (cornerBlockSpan Q.val U t i i:Set A))
    (fun Y hY=>by
      obtain ⟨P,rfl⟩:=hY
      exact subset_closure (cornerCentered_complex_poly_mem τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i P))
    (isClosed_closure.preimage (cornerCenteredLift_cont τ Q)) hX
  change cornerCenteredLift τ Q X∈(cornerBlockSpan Q.val U t i i).topologicalClosure at h
  have he:actualCornerComplexTraceCLM τ Q X=0:=hZ
  unfold cornerCenteredLift at h
  rwa [he,zero_smul,sub_zero] at h

end R587
