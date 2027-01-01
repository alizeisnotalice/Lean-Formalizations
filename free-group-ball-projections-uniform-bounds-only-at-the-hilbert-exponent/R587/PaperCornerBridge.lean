module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerSpectralLaw
public import R587.ActualCornerFreeFamily
public import R587.ActualCornerScalarOrthogonal
@[expose] public section
namespace R587
open MeasureTheory Set Polynomial Polynomial.Chebyshev
open scoped CStarAlgebra ComplexOrder ENNReal
noncomputable section
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
-- R587.paperCornerPolynomialSet is defined in the literal public mathematical vocabulary.
theorem paperLemma3_1_free (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i)):
    ∀w:List (ℕ×CornerType Q),w≠[]→
      (∀x∈w,x.2∈paperCornerPolynomialSet Q U t x.1 ∧ (actualCornerTrace τ Q hTr₀).complexTrace x.2=0)→
      w.IsChain (fun a b=>a.1≠b.1)→
      (actualCornerTrace τ Q hTr₀).complexTrace (freeWordValue w)=0:=by
  intro w hw hM hChain
  apply actual_corner_free_family τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh w hw
  exact ⟨hM,hChain⟩
theorem paperLemma3_1_law (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)
    (f:ℝ→ℝ)(hf:Continuous f):
    (actualCornerTrace τ Q hTr₀).realTrace (cfc f (actualCornerRadial Q U t i))=
      ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma t):=actual_corner_continuous_law τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i f hf
theorem paperLemma3_1_orthonormal {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(m n:ℕ):
    cornerScalarInner σ m n=if m=n then 1 else 0:=cornerScalarInner_orthonormal hσ hσ1 m n
end
end R587
