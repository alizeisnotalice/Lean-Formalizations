module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualCornerHaarTrace
public import R587.ActualCornerWordRecurrence
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
-- Exact definition is in OriginalScopeWordVocabulary.

-- Exact definition is in OriginalScopeWordVocabulary.

def cornerTokenGap (Q:A)(t:ℝ)(a b:CornerToken):A:=
  if a.1=b.1 ∧ a.2≠b.2 then Q-t•1 else Q

def cornerTokenTail (Q:A)(U:ℕ→unitary A)(t:ℝ)(a:CornerToken):List CornerToken→A
  | []=>1
  | b::w=>cornerTokenGap Q t a b*cornerLetterValue (Q-t•1) U (cornerTokenLetter b)*cornerTokenTail Q U t b w

def cornerTokenWord (Q:A)(U:ℕ→unitary A)(t:ℝ):List CornerToken→A
  | []=>Q
  | a::w=>Q*cornerLetterValue (Q-t•1) U (cornerTokenLetter a)*cornerTokenTail Q U t a w*Q

theorem cornerToken_allowed {a b:CornerToken}(h:¬(a.1=b.1∧a.2≠b.2)):
    cornerAllowed (cornerTokenLetter a) (cornerTokenLetter b):=by
  unfold cornerAllowed cornerTokenLetter CornerLetter.key
  by_cases hi:a.1=b.1
  · have hs:a.2=b.2:=by by_contra H;exact h ⟨hi,H⟩
    right
    exact ⟨by rw [hi,hs],by simp⟩
  · left;change a.1+1≠b.1+1;omega

theorem cornerToken_gap_allowed (a:CornerToken):
    cornerAllowed (cornerTokenLetter a) CornerLetter.gap ∧ cornerAllowed CornerLetter.gap (cornerTokenLetter a):=by
  constructor <;> left <;> simp [cornerTokenLetter,CornerLetter.key]

theorem cornerLetterProd_append (Z:A)(U:ℕ→unitary A)(u v:List CornerLetter):
    cornerLetterProd Z U (u++v)=cornerLetterProd Z U u*cornerLetterProd Z U v:=by
  simp [cornerLetterProd]

theorem actual_corner_tail_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (a:CornerToken)(w:List CornerToken)(v:List CornerLetter)
    (hV:v.getLast?=some (cornerTokenLetter a))(hc:v.IsChain cornerAllowed):
    τ.complexTrace (cornerLetterProd (Q-t•1) U v * cornerTokenTail Q U t a w)=0:=by
  let Z:=Q-t•(1:A)
  have hZ:Z∈F 0:=(F 0).sub_mem hQ ((F 0).smul_mem (F 0).one_mem t)
  have hZ0:τ.complexTrace Z=0:=by
    unfold Z
    rw [map_sub]
    have H:τ.complexTrace (t•(1:A))=t•τ.complexTrace (1:A):=τ.complexTrace.toLinearMap.map_smul_of_tower t (1:A)
    rw [H,τ.normalized,hTr,Complex.real_smul,mul_one,sub_self]
  induction w generalizing a v with
  | nil=>
    rw [cornerTokenTail,mul_one]
    exact actual_corner_allowed_trace_zero τ F hF Z hZ hZ0 U hU hh v (by intro h;rw [h] at hV;contradiction) hc
  | cons b w ih=>
    let vg:=v++[CornerLetter.gap,cornerTokenLetter b]
    have hvg:vg.getLast?=some (cornerTokenLetter b):=by simp [vg]
    have hcvg:vg.IsChain cornerAllowed:=hc.append
      (List.isChain_cons_cons.mpr ⟨(cornerToken_gap_allowed b).2,List.isChain_singleton _⟩)
      (by intro x hx y hy;rw [hV] at hx;have hx':cornerTokenLetter a=x:=by simpa using hx
          have hy':CornerLetter.gap=y:=by simpa using hy
          rw [←hx',←hy'];exact (cornerToken_gap_allowed a).1)
    have Hg:=ih b vg hvg hcvg
    change τ.complexTrace (cornerLetterProd Z U vg*cornerTokenTail Q U t b w)=0 at Hg
    rw [show vg=v++[CornerLetter.gap,cornerTokenLetter b] from rfl,cornerLetterProd_append,
      show cornerLetterProd Z U [CornerLetter.gap,cornerTokenLetter b]=Z*cornerLetterValue Z U (cornerTokenLetter b) by simp [cornerLetterProd,cornerLetterValue],mul_assoc] at Hg
    unfold cornerTokenTail
    unfold cornerTokenGap
    split
    · change τ.complexTrace (cornerLetterProd Z U v * (Z*cornerLetterValue Z U (cornerTokenLetter b)*cornerTokenTail Q U t b w))=0
      simpa only [mul_assoc] using Hg
    · rename_i hNo
      let vs:=v++[cornerTokenLetter b]
      have hvs:vs.getLast?=some (cornerTokenLetter b):=by simp [vs]
      have hcvs:vs.IsChain cornerAllowed:=hc.append (List.isChain_singleton _) (by
        intro x hx y hy
        rw [hV] at hx
        have hx':cornerTokenLetter a=x:=by simpa using hx
        have hy':cornerTokenLetter b=y:=by simpa using hy
        rw [←hx',←hy'];exact cornerToken_allowed hNo)
      have Hs:=ih b vs hvs hcvs
      change τ.complexTrace (cornerLetterProd Z U vs*cornerTokenTail Q U t b w)=0 at Hs
      rw [show vs=v++[cornerTokenLetter b] from rfl,cornerLetterProd_append,show cornerLetterProd Z U [cornerTokenLetter b]=cornerLetterValue Z U (cornerTokenLetter b) by simp [cornerLetterProd]] at Hs
      change τ.complexTrace (cornerLetterProd Z U v*(Q*cornerLetterValue Z U (cornerTokenLetter b)*cornerTokenTail Q U t b w))=0
      have he:Q=Z+t•1:=by unfold Z;abel
      let R:=cornerTokenTail Q U t b w
      change τ.complexTrace (cornerLetterProd Z U v*(Q*cornerLetterValue Z U (cornerTokenLetter b)*R))=0
      have hMap (x:A):τ.complexTrace (t•x)=t•τ.complexTrace x:=τ.complexTrace.toLinearMap.map_smul_of_tower t x
      rw [show Q*cornerLetterValue Z U (cornerTokenLetter b)=(Z+t•1)*cornerLetterValue Z U (cornerTokenLetter b) from congrArg (fun D:A=>D*cornerLetterValue Z U (cornerTokenLetter b)) he,
        add_mul,add_mul,mul_add,map_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul,hMap]
      dsimp only [R]
      simp only [mul_assoc] at Hg Hs ⊢
      rw [Hg,Hs,smul_zero,add_zero]

theorem actual_corner_token_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)(hQ2:Q*Q=Q)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (a:CornerToken)(w:List CornerToken):
    τ.complexTrace (cornerTokenWord Q U t (a::w))=0:=by
  let Z:=Q-t•(1:A)
  let V:=cornerLetterValue Z U (cornerTokenLetter a)
  have H₁:=actual_corner_tail_trace_zero τ F hF Q hQ hTr U hU hh a w [CornerLetter.gap,cornerTokenLetter a] rfl
    (List.isChain_cons_cons.mpr ⟨(cornerToken_gap_allowed a).2,List.isChain_singleton _⟩)
  have H₂:=actual_corner_tail_trace_zero τ F hF Q hQ hTr U hU hh a w [cornerTokenLetter a] rfl (List.isChain_singleton _)
  change τ.complexTrace (cornerLetterProd Z U [CornerLetter.gap,cornerTokenLetter a]*cornerTokenTail Q U t a w)=0 at H₁
  change τ.complexTrace (cornerLetterProd Z U [cornerTokenLetter a]*cornerTokenTail Q U t a w)=0 at H₂
  rw [show cornerLetterProd Z U [CornerLetter.gap,cornerTokenLetter a]=Z*V by simp [cornerLetterProd,cornerLetterValue,V]] at H₁
  rw [show cornerLetterProd Z U [cornerTokenLetter a]=V by simp [cornerLetterProd,V]] at H₂
  change τ.complexTrace (Q*V*cornerTokenTail Q U t a w*Q)=0
  rw [τ.tracial _ Q,←mul_assoc Q (Q*V),←mul_assoc Q Q V,hQ2]
  have he:Q=Z+t•1:=by unfold Z;abel
  let R:=cornerTokenTail Q U t a w
  change τ.complexTrace (Q*V*R)=0
  have hMap (x:A):τ.complexTrace (t•x)=t•τ.complexTrace x:=τ.complexTrace.toLinearMap.map_smul_of_tower t x
  rw [show Q*V=(Z+t•1)*V from congrArg (fun D:A=>D*V) he,add_mul,add_mul,map_add,smul_mul_assoc,one_mul,smul_mul_assoc,hMap]
  dsimp only [R]
  rw [H₁,H₂,smul_zero,add_zero]

end R587
