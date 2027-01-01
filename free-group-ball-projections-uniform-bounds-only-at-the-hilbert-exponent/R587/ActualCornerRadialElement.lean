module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerBlockSpan
public import R587.ActualCornerPolySpan
@[expose] public section
noncomputable section
namespace R587
open Polynomial
open Polynomial.Chebyshev
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.actualCornerRadial is defined in the literal public mathematical vocabulary.

theorem actualCornerRadial_coe (Q:TracialProjection A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ):
    (actualCornerRadial Q U t i:A)=cornerRadial Q.val (cornerOrient U i) t:=by
  unfold actualCornerRadial cornerRadial
  change (1/(2*cornerRoot t):ℝ)•(Q.val*(U i:A)*Q.val+Q.val*((U i)⁻¹:unitary A).val*Q.val)=_
  simp [cornerSignSum,cornerTailSum,cornerOrient,cornerLetterValue,cornerTokenLetter]

theorem actualCornerRadial_selfadjoint (Q:TracialProjection A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ):
    IsSelfAdjoint (actualCornerRadial Q U t i):=by
  apply Subtype.ext
  change star (actualCornerRadial Q U t i:A)=(actualCornerRadial Q U t i:A)
  rw [actualCornerRadial_coe,cornerRadial]
  change star ((1/(2*cornerRoot t):ℝ)•(Q.val*(U i:A)*Q.val+Q.val*((U i)⁻¹:unitary A).val*Q.val))=_
  change _=(1/(2*cornerRoot t):ℝ)•(Q.val*(U i:A)*Q.val+Q.val*((U i)⁻¹:unitary A).val*Q.val)
  rw [star_smul,star_trivial,star_add,star_mul,star_mul,star_mul,star_mul,
    show star Q.val=Q.val from Q.selfadjoint]
  simp only [mul_assoc]
  rw [show star (U i:A)=((U i)⁻¹:unitary A).val from rfl,show star ((U i)⁻¹:unitary A).val=(U i:A) from star_star _ ,add_comm]

theorem actualCorner_aeval_U (Q:TracialProjection A)(S:CornerType Q)(n:ℕ):
    ((Polynomial.aeval S (U ℝ (n:ℤ)):CornerType Q):A)=cornerChebU Q.val (S:A) n:=by
  induction n using Nat.twoStepInduction with
  | zero=>change ((Polynomial.aeval S (U ℝ 0):CornerType Q):A)=_;rw [U_zero,map_one,actualCorner_one];rfl
  | one=>
    change ((Polynomial.aeval S (U ℝ 1):CornerType Q):A)=_
    rw [U_one,map_mul,map_ofNat,aeval_X,←map_ofNat (algebraMap ℝ (CornerType Q)) 2]
    change (algebraMap ℝ (CornerType Q) 2 * S:CornerType Q).val=_
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    rfl
  | more n h₀ h₁=>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by omega,U_add_two,map_sub,map_mul,map_mul,map_ofNat,aeval_X,←map_ofNat (algebraMap ℝ (CornerType Q)) 2]
    change (((algebraMap ℝ (CornerType Q) 2)*S)*Polynomial.aeval S (U ℝ ((n:ℤ)+1))-
      Polynomial.aeval S (U ℝ (n:ℤ)):CornerType Q).val=_
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    change ((2:ℝ)•(S:A))*((Polynomial.aeval S (U ℝ ((n:ℤ)+1)):CornerType Q):A)-
      ((Polynomial.aeval S (U ℝ (n:ℤ)):CornerType Q):A)=_
    rw [←show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by omega,h₁,h₀]
    rfl

theorem actualCorner_aeval_P (Q:TracialProjection A)(S:CornerType Q)(t:ℝ)(n:ℕ):
    ((Polynomial.aeval S (cornerScalarPoly (cornerSigma t) n):CornerType Q):A)=cornerChebP Q.val (S:A) t n:=by
  cases n with
  | zero=>rw [cornerScalarPoly,map_one,actualCorner_one];rfl
  | succ n=>
    rw [cornerScalarPoly,map_mul,map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_C]
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    change (Real.sqrt (1+cornerSigma t))⁻¹•
      (((Polynomial.aeval S (U ℝ ((n+1:ℕ):ℤ)):CornerType Q):A)-cornerSigma t•
        ((Polynomial.aeval S (U ℝ (((n+1:ℕ):ℤ)-2)):CornerType Q):A))=_
    rw [actualCorner_aeval_U]
    cases n with
    | zero=>
      norm_num [U_neg_one,cornerChebP]
    | succ n=>
      rw [show (((n+1+1:ℕ):ℤ)-2)=(n:ℤ) by omega,actualCorner_aeval_U]
      rfl

end R587
