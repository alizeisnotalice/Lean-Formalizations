module
public import R533.ActualMissingStrict
public import R533.ActualLengthFourDiameter

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators

def apRow (j:Fin 4):Fin 4→ℤ:=![![0,1,-2,1],![1,0,-2,1],![1,-2,0,1],![1,-2,1,0]] j

def apStep(A B H:ℕ)(j:Fin 4):ℕ:=![B-A,B,A,A] j

def apMid(j:Fin 4):Fin 4:=![2,2,1,1] j

theorem apRow_missing(j:Fin 4):(apRow j) j=0:=by fin_cases j <;> decide

theorem apRow_support(j i:Fin 4)(hi:i≠j):(apRow j) i≠0:=by
  fin_cases j <;> fin_cases i <;> first | contradiction | decide

theorem apRow_len(j:Fin 4):relationLength (apRow j)=4:=by fin_cases j <;> decide

theorem apStep_pos {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4):0<apStep A B H j:=by
  have hA:=hn.1
  have hB:=hn.2.1
  fin_cases j <;> simp[apStep] <;> omega

theorem affineBasis_neg_second {m:ℕ}{n k b:Fin m→ℤ}(h:affineBasis n k b):affineBasis n k (-b):=by
  constructor
  · intro u
    constructor
    · intro hu
      obtain ⟨p,q,hp⟩:=(h.1 u).1 hu
      exact ⟨p,-q,fun i=>by simp only[Pi.neg_apply];rw[hp i];ring⟩
    · rintro ⟨p,q,hp⟩
      apply (h.1 u).2
      exact ⟨p,-q,fun i=>by rw[hp i];simp only[Pi.neg_apply];ring⟩
  · intro p q h0
    have H:∀i,p*k i+(-q)*b i=0:=by intro i;simpa using h0 i
    obtain ⟨hp,hq⟩:=h.2 p (-q) H
    exact ⟨hp,by omega⟩

theorem apRow_affine_step_eq {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    (h:affineRelation (fourTuple A B H) (apRow j)):
    match j.val with
    | 0=>H=B+apStep A B H j
    | 1=>H=2*B
    | 2=>H=2*A
    | _=>B=2*A:=by
  have hAB:=hn.2.1
  fin_cases j <;> norm_num[affineRelation,Fin.sum_univ_four,apRow,apStep,fourTuple] at h ⊢ <;> omega

theorem apRow_basis_abs {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    {b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) (apRow j) b):
    (b j).natAbs=apStep A B H j:=by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=normalized_four_abs_minors hn h
  have hRel:affineRelation (fourTuple A B H) (apRow j):=(twoRows_are_relations h.1).1
  have hAB:=hn.2.1
  fin_cases j <;> norm_num[pairMinor,affineRelation,apRow,apStep,Fin.sum_univ_four,fourTuple] at h01 h02 h03 hRel ⊢ <;> omega

theorem apRow_basis_positive {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    (hAP:affineRelation (fourTuple A B H) (apRow j)):
    ∃b,affineBasis (fourTuple A B H) (apRow j) b∧b j=(apStep A B H j:ℤ):=by
  have hK:∃i,apRow j i≠0:=by
    by_contra! h
    have hL:=apRow_len j
    simp[relationLength,h] at hL
  have hs:shortestAffineRelation (fourTuple A B H) (apRow j):=by
    refine ⟨hAP,hK,fun u hu hu' =>?_⟩
    rw[apRow_len]
    exact (affine_relation_length_ge_four (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hu hu').2
  obtain ⟨k,b,hb⟩:=normalized_four_basis_exists hn
  obtain ⟨b,hb⟩:=shortest_completes_basis hb hs
  have hAbs:=apRow_basis_abs hn j hb
  by_cases hp:0≤b j
  · exact ⟨b,hb,by omega⟩
  · exact ⟨-b,affineBasis_neg_second hb,by change -b j=_;omega⟩

noncomputable section
theorem apRow_alpha_formula {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    {b:Fin 4→ℤ}(hb:affineBasis (fourTuple A B H) (apRow j) b):
    relationDot b (fun i=>angleSign (apRow j i)*(π/relationLength (apRow j)))=
      (π/4)*(-(b j:ℝ)-2*(b (apMid j):ℝ)):=by
  have H:∑i,b i=0:=(twoRows_are_relations hb.1).2.1
  have H':(b 0:ℝ)+(b 1:ℝ)+(b 2:ℝ)+(b 3:ℝ)=0:=by
    rw[Fin.sum_univ_four] at H
    exact_mod_cast H
  rw[apRow_len]
  unfold relationDot
  fin_cases j <;> norm_num[Fin.sum_univ_four,apRow,apMid,angleSign] <;> linear_combination (π/4)*H'
end
end R533.Actual
