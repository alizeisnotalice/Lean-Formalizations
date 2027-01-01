module
public import R587.ActualCornerTokenTrace
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

theorem corner_gap_square (Q:A)(hQ:Q*Q=Q)(t:ℝ):
    (Q-t•1)*(Q-t•1)=(1-2*t)•(Q-t•1)+(t*(1-t))•(1:A):=by
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hQ,smul_smul,smul_sub,sub_smul,one_smul]
  module

theorem cornerLetter_reduction {a b:CornerLetter}(h:¬cornerAllowed a b):
    (a=.gap ∧ b=.gap) ∨ ∃i s,a=.haar i s ∧ b=.haar i (!s):=by
  cases a <;> cases b
  · exact Or.inl ⟨rfl,rfl⟩
  · exfalso;apply h;left;simp [CornerLetter.key]
  · exfalso;apply h;left;simp [CornerLetter.key]
  · rename_i i s j r
    have hij:i=j:=by
      by_contra hn
      apply h
      left
      simp [CornerLetter.key,hn]
    subst j
    have hs:s≠r:=by
      intro he
      subst r
      apply h
      right
      simp
    exact Or.inr ⟨i,s,rfl,by cases s <;> cases r <;> simp_all⟩

theorem corner_gap_pair_trace {D:Type*}[CStarAlgebra D][PartialOrder D][StarOrderedRing D]
    (φ:ComplexTracialState D)(P:D)(hP:P*P=P)(T:ℕ→unitary D)(t:ℝ)(p q:List CornerLetter):
    φ.complexTrace (cornerLetterProd (P-t•1) T (p++CornerLetter.gap::CornerLetter.gap::q))=
      (1-2*t)•φ.complexTrace (cornerLetterProd (P-t•1) T (p++CornerLetter.gap::q))+
      (t*(1-t))•φ.complexTrace (cornerLetterProd (P-t•1) T (p++q)):=by
  have hMap (c:ℝ)(x:D):φ.complexTrace (c•x)=c•φ.complexTrace x:=φ.complexTrace.toLinearMap.map_smul_of_tower c x
  rw [cornerLetterProd_append,show cornerLetterProd (P-t•1) T (CornerLetter.gap::CornerLetter.gap::q)=
    (P-t•1)*(P-t•1)*cornerLetterProd (P-t•1) T q by simp [cornerLetterProd,cornerLetterValue,mul_assoc],
    corner_gap_square P hP t,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,one_mul,map_add,
    hMap,hMap]
  rw [cornerLetterProd_append,cornerLetterProd_append]
  simp [cornerLetterProd,cornerLetterValue,mul_assoc]

theorem corner_inverse_pair {D:Type*}[CStarAlgebra D][PartialOrder D][StarOrderedRing D](P:D)(T:ℕ→unitary D)(p q:List CornerLetter)(i:ℕ)(s:Bool):
    cornerLetterProd P T (p++CornerLetter.haar i s::CornerLetter.haar i (!s)::q)=cornerLetterProd P T (p++q):=by
  rw [cornerLetterProd_append,cornerLetterProd_append]
  cases s
  · change _=_
    simp only [Bool.not_false,cornerLetterProd,List.map_cons,List.prod_cons,cornerLetterValue,←mul_assoc]
    rw [mul_assoc _ ((T i:D)) (((T i)⁻¹:unitary D):D)]
    have h:(T i:D)*(((T i)⁻¹:unitary D):D)=1:=(T i).property.2
    rw [h,mul_one]
  · simp only [Bool.not_true,cornerLetterProd,List.map_cons,List.prod_cons,cornerLetterValue,←mul_assoc]
    rw [mul_assoc _ (((T i)⁻¹:unitary D):D) ((T i:D))]
    have h:(((T i)⁻¹:unitary D):D)*(T i:D)=1:=(T i).property.1
    rw [h,mul_one]

/-- Direct joint centered *-moment uniqueness for a projection of fixed
trace and a freely independent family of Haar unitaries. Unlike a
model-specific argument, arbitrary finite or infinite tracial algebras
with these free families are covered. The proof is a length induction
on all words: only Q's centered quadratic relation and inverse
unitary cancellation occur before the genuine reduced free trace. -/
theorem actual_centered_corner_joint_moment_transport
    (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (F:ℕ→StarSubalgebra ℂ A)(G:ℕ→StarSubalgebra ℂ B)
    (hF:FreeFamily τ F)(hG:FreeFamily ρ G)(Q:A)(R:B)(t:ℝ)
    (hQ:Q∈F 0)(hR:R∈G 0)
    (htQ:τ.complexTrace Q=t)(htR:ρ.complexTrace R=t)
    (hQQ:Q*Q=Q)(hRR:R*R=R)
    (U:ℕ→unitary A)(V:ℕ→unitary B)
    (hU:∀i,(U i:A)∈F (i+1))(hV:∀i,(V i:B)∈G (i+1))
    (hhU:∀i,TracialHaarUnitary τ (U i))(hhV:∀i,TracialHaarUnitary ρ (V i))
    (w:List CornerLetter):
    τ.complexTrace (cornerLetterProd (Q-t•1) U w)=
      ρ.complexTrace (cornerLetterProd (R-t•1) V w):=by
  let Z:=Q-t•(1:A)
  let W:=R-t•(1:B)
  have hZ:Z∈F 0:=(F 0).sub_mem hQ ((F 0).smul_mem (F 0).one_mem t)
  have hW:W∈G 0:=(G 0).sub_mem hR ((G 0).smul_mem (G 0).one_mem t)
  have hz:τ.complexTrace Z=0:=by
    unfold Z
    have H:τ.complexTrace (t•(1:A))=t•τ.complexTrace (1:A):=τ.complexTrace.toLinearMap.map_smul_of_tower t (1:A)
    rw [map_sub,H,τ.normalized,htQ,Complex.real_smul,mul_one,sub_self]
  have hw:ρ.complexTrace W=0:=by
    unfold W
    have H:ρ.complexTrace (t•(1:B))=t•ρ.complexTrace (1:B):=ρ.complexTrace.toLinearMap.map_smul_of_tower t (1:B)
    rw [map_sub,H,ρ.normalized,htR,Complex.real_smul,mul_one,sub_self]
  change τ.complexTrace (cornerLetterProd Z U w)=ρ.complexTrace (cornerLetterProd W V w)
  induction hlen:w.length using Nat.strong_induction_on generalizing w with
  | ind m ih=>
    by_cases hn:w=[]
    · subst w; simp [cornerLetterProd,τ.normalized,ρ.normalized]
    by_cases hc:w.IsChain cornerAllowed
    · rw [actual_corner_allowed_trace_zero τ F hF Z hZ hz U hU hhU w hn hc,
        actual_corner_allowed_trace_zero ρ G hG W hW hw V hV hhV w hn hc]
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
    push_neg at hc
    obtain ⟨a,b,p,q,he,hab⟩:=hc
    have h1:=ih (p++q).length (by rw [←hlen,he];simp) (p++q) rfl
    rcases cornerLetter_reduction hab with ⟨rfl,rfl⟩|⟨i,s,rfl,rfl⟩
    · have h2:=ih (p++CornerLetter.gap::q).length (by rw [←hlen,he];simp) (p++CornerLetter.gap::q) rfl
      rw [he] 
      change τ.complexTrace (cornerLetterProd (Q-t•1) U _) = ρ.complexTrace (cornerLetterProd (R-t•1) V _)
      rw [corner_gap_pair_trace τ Q hQQ U t p q,corner_gap_pair_trace ρ R hRR V t p q]
      exact congrArg₂ (·+·) (congrArg ((1-2*t)•·) h2) (congrArg ((t*(1-t))•·) h1)
    · rw [he,corner_inverse_pair,corner_inverse_pair,h1]

end R587
