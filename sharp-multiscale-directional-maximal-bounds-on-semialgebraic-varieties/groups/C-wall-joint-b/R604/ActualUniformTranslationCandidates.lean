module
public import R604.ActualTranslationWitnessQE

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadTranslationGraphValue {n:ℕ}(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(y:Ambient n)(t:ℝ):Finset ℝ:=
  if t∈S y then {g y t} else ∅

theorem cadTranslationGraphValue_card {n:ℕ}(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(y:Ambient n)(t:ℝ):
    (cadTranslationGraphValue S g y t).card≤1:=by unfold cadTranslationGraphValue;split <;> simp

theorem cadTranslationGraphValue_exact {n:ℕ}(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(y:Ambient n)(t q:ℝ):
    q∈cadTranslationGraphValue S g y t↔t∈S y∧q=g y t:=by
  unfold cadTranslationGraphValue
  by_cases h:t∈S y <;> simp [h]

def cadTranslationEnds {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n)(a c:ℝ):Finset ℝ:=
  insert a (insert c (cadDerivativeSignCut A hS hD y))

theorem cadTranslationEnds_card {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n)(a c:ℝ):
    (cadTranslationEnds A hS hD y a c).card≤cadDerivativeSignCutCard n D+2:=by
  unfold cadTranslationEnds
  have H:=cadDerivativeSignCut_card A hS hD y
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right H 1)) 1)

theorem cadTranslationEnds_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n)(a c t:ℝ):
    t∈cadTranslationEnds A hS hD y a c↔(cadDerivativeSignCutFormula A hS hD).holds (concatAmbient y (scalarPoint t))∨t=a∨t=c:=by
  unfold cadTranslationEnds
  rw [cadDerivativeSignCutFormula_exact]
  simp only [Finset.mem_insert]
  tauto

def cadTranslationPairCandidates {n:ℕ}(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)
    (C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ)(y:Ambient n)(l r:ℝ)(p:ℝ×ℝ):Finset ℝ:=
  cadTranslationGraphValue S g y p.1∪cadTranslationGraphValue S g y ((p.1+p.2)/2)∪C y p.1 p.2 l r

def cadTranslationAllCandidates {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    (S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ)(y:Ambient n)(a c l r:ℝ):Finset ℝ:=
  ((cadTranslationEnds A hS hD y a c).product (cadTranslationEnds A hS hD y a c)).biUnion (cadTranslationPairCandidates S g C y l r)

def cadTranslationAllCandidatesCard (n D:ℕ):ℕ:=(cadDerivativeSignCutCard n D+2)^2*(cadMonotoneTranslationCard n D+2)

theorem cadTranslationAllCandidates_card {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    (S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)(C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ)
    (hC:∀y a c l r,(C y a c l r).card≤cadMonotoneTranslationCard n D)(y:Ambient n)(a c l r:ℝ):
    (cadTranslationAllCandidates A hS hD S g C y a c l r).card≤cadTranslationAllCandidatesCard n D:=by
  let E:=cadTranslationEnds A hS hD y a c
  have hE:E.card≤cadDerivativeSignCutCard n D+2:=cadTranslationEnds_card A hS hD y a c
  have hPair:∀p:ℝ×ℝ,(cadTranslationPairCandidates S g C y l r p).card≤cadMonotoneTranslationCard n D+2:=by
    intro p
    unfold cadTranslationPairCandidates
    have H1:=Finset.card_union_le (cadTranslationGraphValue S g y p.1) (cadTranslationGraphValue S g y ((p.1+p.2)/2))
    have H2:=Finset.card_union_le (cadTranslationGraphValue S g y p.1∪cadTranslationGraphValue S g y ((p.1+p.2)/2)) (C y p.1 p.2 l r)
    have H3:=cadTranslationGraphValue_card S g y p.1
    have H4:=cadTranslationGraphValue_card S g y ((p.1+p.2)/2)
    have H5:=hC y p.1 p.2 l r
    omega
  unfold cadTranslationAllCandidates cadTranslationAllCandidatesCard
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun p hp=>hPair p)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  change (E ×ˢ E).card*(cadMonotoneTranslationCard n D+2)≤_
  rw [Finset.card_product,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hE hE)

theorem cadTranslationAllCandidates_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (B:SAExpr (n+5))(C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ)
    (hB:∀y a c l r q,B.holds (cadTuplePoint y ![a,c,l,r,q])↔q∈C y a c l r)
    (y:Ambient n)(hy:y∈V)(a c l r q:ℝ):
    q∈cadTranslationAllCandidates A hS hD S g C y a c l r↔
    ∃α β:ℝ,((cadDerivativeSignCutFormula A hS hD).holds (concatAmbient y (scalarPoint α))∨α=a∨α=c)∧
      ((cadDerivativeSignCutFormula A hS hD).holds (concatAmbient y (scalarPoint β))∨β=a∨β=c)∧
      (A.holds (cadTuplePoint y ![α,q])∨A.holds (cadTuplePoint y ![(α+β)/2,q])∨B.holds (cadTuplePoint y ![α,β,l,r,q])):=by
  have hG:∀t:ℝ,q∈cadTranslationGraphValue S g y t↔A.holds (cadTuplePoint y ![t,q]):=by
    intro t
    rw [cadTranslationGraphValue_exact]
    change _↔cadTuplePoint y ![t,q]∈A.denotation
    rw [ha,parameterizedScalarGraphOn_tuple_exact]
    simp [hy]
  unfold cadTranslationAllCandidates cadTranslationPairCandidates
  simp only [Finset.mem_biUnion,Finset.mem_union,hG,←hB]
  constructor
  · rintro ⟨⟨α,β⟩,hEnds,hQ⟩
    have hE: (α,β)∈(cadTranslationEnds A hS hD y a c ×ˢ cadTranslationEnds A hS hD y a c):=hEnds
    obtain ⟨hα,hβ⟩:=Finset.mem_product.mp hE
    exact ⟨α,β,(cadTranslationEnds_exact _ _ _ _ _ _ _).mp hα,(cadTranslationEnds_exact _ _ _ _ _ _ _).mp hβ,by tauto⟩
  · rintro ⟨α,β,hα,hβ,hQ⟩
    refine ⟨(α,β),?_,by tauto⟩
    exact Finset.mem_product.mpr ⟨(cadTranslationEnds_exact _ _ _ _ _ _ _).mpr hα,(cadTranslationEnds_exact _ _ _ _ _ _ _).mpr hβ⟩

end
end R604
