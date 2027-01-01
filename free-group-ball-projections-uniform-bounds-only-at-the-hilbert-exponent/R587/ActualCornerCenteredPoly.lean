module
public import R587.ActualCornerSpectralSupport
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open Polynomial Set
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def cornerCenteredLift (τ:ComplexTracialState A)(Q:TracialProjection A)(X:CornerType Q):A:=
  (X:A)-actualCornerComplexTraceCLM τ Q X•Q.val

theorem cornerCenteredLift_add (τ:ComplexTracialState A)(Q:TracialProjection A)(X Y:CornerType Q):
    cornerCenteredLift τ Q (X+Y)=cornerCenteredLift τ Q X+cornerCenteredLift τ Q Y:=by
  unfold cornerCenteredLift
  change (X:A)+(Y:A)-actualCornerComplexTraceCLM τ Q (X+Y)•Q.val=_
  rw [map_add,add_smul]
  abel

theorem cornerCenteredLift_smul (τ:ComplexTracialState A)(Q:TracialProjection A)(c:ℂ)(X:CornerType Q):
    cornerCenteredLift τ Q (c•X)=c•cornerCenteredLift τ Q X:=by
  unfold cornerCenteredLift
  change c•(X:A)-actualCornerComplexTraceCLM τ Q (c•X)•Q.val=_
  rw [map_smul,smul_eq_mul,smul_sub,smul_smul]

theorem cornerCenteredLift_one (τ:ComplexTracialState A)(Q:TracialProjection A)(hQ:0<τ.realTrace Q.val):
    cornerCenteredLift τ Q 1=0:=by
  unfold cornerCenteredLift
  rw [actualCorner_one,show actualCornerComplexTraceCLM τ Q 1=1 from (actualCornerTrace τ Q hQ).normalized,one_smul,sub_self]

theorem cornerCenteredLift_zero (τ:ComplexTracialState A)(Q:TracialProjection A):
    cornerCenteredLift τ Q 0=0:=by simp [cornerCenteredLift]

theorem cornerCenteredLift_cont (τ:ComplexTracialState A)(Q:TracialProjection A):
    Continuous (cornerCenteredLift τ Q):=continuous_subtype_val.sub ((actualCornerComplexTraceCLM τ Q).continuous.smul continuous_const)

theorem cornerCentered_real_poly_mem (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)(P:Polynomial ℝ):
    cornerCenteredLift τ Q (Polynomial.aeval (actualCornerRadial Q U t i) P)∈cornerBlockSpan Q.val U t i i:=by
  have hP:=cornerScalarPoly_span_all (cornerSigma_nonneg ht ht1) P
  let s:=actualCornerRadial Q U t i
  change cornerCenteredLift τ Q (Polynomial.aeval s P)∈_
  induction hP using Submodule.span_induction with
  | mem p hp=>
    obtain ⟨n,rfl⟩:=hp
    cases n with
    | zero=>rw [cornerScalarPoly,map_one,cornerCenteredLift_one τ Q hTr₀];exact Submodule.zero_mem _
    | succ n=>
      unfold cornerCenteredLift
      rw [actualCornerComplexTraceCLM_apply,actualCorner_aeval_P,actualCornerRadial_coe,
        actual_corner_cheb_trace_zero τ F hF Q.val ht (by linarith) hQ hTr Q.idem U hU hh i n,smul_zero,zero_smul,sub_zero]
      exact cornerChebP_block Q.val Q.idem U ht (by linarith) i n
  | zero=>rw [map_zero,cornerCenteredLift_zero];exact Submodule.zero_mem _
  | add p q hp hq ihp ihq=>rw [map_add,cornerCenteredLift_add];exact (cornerBlockSpan Q.val U t i i).add_mem ihp ihq
  | smul c p hp ih=>
    rw [map_smul]
    change cornerCenteredLift τ Q ((c:ℂ)•Polynomial.aeval s p)∈_
    rw [cornerCenteredLift_smul]
    exact (cornerBlockSpan Q.val U t i i).smul_mem _ ih

theorem cornerCentered_complex_poly_mem (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)(P:Polynomial ℂ):
    cornerCenteredLift τ Q (Polynomial.aeval (actualCornerRadial Q U t i) P)∈cornerBlockSpan Q.val U t i i:=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>rw [map_add,cornerCenteredLift_add];exact (cornerBlockSpan Q.val U t i i).add_mem hp hq
  | monomial n c=>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,cornerCenteredLift_smul]
    apply (cornerBlockSpan Q.val U t i i).smul_mem
    convert cornerCentered_real_poly_mem τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i ((X:Polynomial ℝ)^n) using 1
    rw [map_pow,aeval_X]

end R587
