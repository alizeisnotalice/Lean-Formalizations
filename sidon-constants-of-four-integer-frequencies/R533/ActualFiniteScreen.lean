module
public import R533.ActualDistinctReduction

@[expose] public section
namespace R533.Actual
open Finset Set
open scoped BigOperators
noncomputable section

def screenRow (half a b c:ℕ):Fin 4→ℤ:=
  let x:ℤ:=(a:ℤ)-half
  let y:ℤ:=(b:ℤ)-half
  let z:ℤ:=(c:ℤ)-half
  ![x,y,z,-x-y-z]

def screenRows (l:ℕ):List (Fin 4→ℤ):=
  ((List.range (l+1)).flatMap fun a=>
    (List.range (l+1)).flatMap fun b=>
      (List.range (l+1)).map fun c=>screenRow (l/2) a b c).filter
      (fun k=>decide (relationLength k=l))

theorem screenRows_sound {l:ℕ}{k:Fin 4→ℤ}(hk:k∈screenRows l):
    (∑i,k i)=0∧relationLength k=l:=by
  unfold screenRows at hk
  obtain ⟨hmem,hL⟩:=List.mem_filter.mp hk
  obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp hmem
  obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp ha
  obtain ⟨c,_,hc⟩:=List.mem_map.mp hb
  subst k
  exact ⟨by simp[screenRow,Fin.sum_univ_four] <;> ring,of_decide_eq_true hL⟩

theorem screenRows_complete {l:ℕ}{k:Fin 4→ℤ}(hk:(∑i,k i)=0)(hl:relationLength k=l):
    k∈screenRows l:=by
  have hHalf(i:Fin 4):(k i).natAbs≤l/2:=by rw[←hl];exact relationLength_coordinate_half hk i
  let a:= (k 0+(l/2:ℕ)).toNat
  let b:= (k 1+(l/2:ℕ)).toNat
  let c:= (k 2+(l/2:ℕ)).toNat
  have h₀:=hHalf 0
  have h₁:=hHalf 1
  have h₂:=hHalf 2
  have ha:a<l+1:=by unfold a;omega
  have hb:b<l+1:=by unfold b;omega
  have hc:c<l+1:=by unfold c;omega
  have he:screenRow (l/2) a b c=k:=by
    funext i
    fin_cases i <;> simp[screenRow,a,b,c] <;> simp[Fin.sum_univ_four] at hk <;> omega
  unfold screenRows
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨c,List.mem_range.mpr hc,he⟩⟩⟩,decide_eq_true_eq.mpr hl⟩

def screenHits (A B H l:ℕ):List (Fin 4→ℤ):=
  (screenRows l).filter (fun k=>decide (∑i,k i*fourTuple A B H i=0))

theorem screenHits_sound {A B H l:ℕ}{k:Fin 4→ℤ}(h:k∈screenHits A B H l):
    affineRelation (fourTuple A B H) k∧relationLength k=l:=by
  unfold screenHits at h
  obtain ⟨hR,hD⟩:=List.mem_filter.mp h
  obtain ⟨h0,hL⟩:=screenRows_sound hR
  exact ⟨⟨h0,of_decide_eq_true hD⟩,hL⟩

theorem screenHits_complete {A B H l:ℕ}{k:Fin 4→ℤ}
    (h:affineRelation (fourTuple A B H) k)(hl:relationLength k=l):
    k∈screenHits A B H l:=
  List.mem_filter.mpr ⟨screenRows_complete h.1 hl,decide_eq_true_eq.mpr h.2⟩

def screenGood (A B H num den:ℕ)(k:Fin 4→ℤ):Bool:=
  decide (∀i:Fin 4,num*(k i).natAbs≤den*2*complementDiameter A B H i)

theorem screenGood_D {A B H num den:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hb:affineBasis (fourTuple A B H) k b)(hd:0<den)
    (hg:screenGood A B H num den k=true):
    (num:ℝ)/den≤transverseDistance k b:=by
  obtain ⟨i,hi,hD⟩:=(normalized_D_formula hn hb).1
  have hh:= (of_decide_eq_true hg : ∀i:Fin 4,num*(k i).natAbs≤den*2*complementDiameter A B H i) i
  have hi':0< |(k i:ℝ)|:=abs_pos.mpr (by exact_mod_cast hi)
  rw[hD]
  apply (div_le_div_iff₀ (by exact_mod_cast hd) hi').2
  rw[←natAbs_real]
  have HH:(num:ℝ)*(k i).natAbs≤(den:ℝ)*2*complementDiameter A B H i:=by exact_mod_cast hh
  linarith

instance (A B H:ℕ):Decidable (normalizedTuple A B H):=by unfold normalizedTuple;infer_instance

def screenTupleValid (A B H:ℕ):Bool:=decide (normalizedTuple A B H)
def screenDistinctExcept (A B H:ℕ):Bool:=decide ((A=2∧B=3∧H=7)∨(A=1∧B=3∧H=8))

def screenDistinctCheck (A B H:ℕ):Bool:=
  if screenTupleValid A B H && !screenDistinctExcept A B H then
    let h4:=screenHits A B H 4
    let h6:=screenHits A B H 6
    let h8:=screenHits A B H 8
    if !h4.isEmpty then true else
    if !h6.isEmpty then h6.any (screenGood A B H 28 5) else
    if !h8.isEmpty then h8.any (screenGood A B H 24 5) else true
  else true

theorem screenDistinctCheck_sound {A B H:ℕ}(hn:normalizedTuple A B H)
    (hd:¬repeatedDifference (fourTuple A B H))
    (hne:¬((A=2∧B=3∧H=7)∨(A=1∧B=3∧H=8)))
    (hc:screenDistinctCheck A B H=true):
    sidonConstant (fourTuple A B H)<Real.sqrt 2:=by
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hL:=actual_shortest_length_even hn hk
  have h4:screenHits A B H 4=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    obtain ⟨hRel,hl⟩:=screenHits_sound hu
    exact hd (length_four_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hRel hl)
  have h6or8:10≤relationLength k∨relationLength k=6∨relationLength k=8:=by
    obtain ⟨r,hr⟩:=hL.1
    have hnot:relationLength k≠4:=fun h=>hd ((shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).1 h)
    omega
  have Hc:screenTupleValid A B H=true:=decide_eq_true_eq.mpr hn
  have He:screenDistinctExcept A B H=false:=decide_eq_false_iff_not.mpr hne
  unfold screenDistinctCheck at hc
  rw[Hc,He,h4] at hc
  simp only[Bool.not_false,Bool.true_and,if_true,List.isEmpty_nil,Bool.not_true,if_false] at hc
  rcases h6or8 with hlarge|h6|h8
  · exact actual_distinct_coarse_threshold hn hk hb hd (Or.inl hlarge)
  · have hmem:k∈screenHits A B H 6:=screenHits_complete hk.1 h6
    have hNon:(screenHits A B H 6).isEmpty=false:=List.isEmpty_eq_false_iff_exists_mem.mpr ⟨k,hmem⟩
    rw[hNon] at hc
    simp only[Bool.not_false,if_true] at hc
    obtain ⟨u,hu,hgood⟩:=List.any_eq_true.mp hc
    obtain ⟨hRel,hLen⟩:=screenHits_sound hu
    have hnu:∃i,u i≠0:=by
      by_contra! H
      simp[relationLength,H] at hLen
    have hu':shortestAffineRelation (fourTuple A B H) u:=⟨hRel,hnu,fun v hv hn=>by rw[hLen,←h6];exact hk.2.2 v hv hn⟩
    obtain ⟨B',hb'⟩:=shortest_completes_basis hb hu'
    exact actual_distinct_coarse_threshold hn hu' hb' hd
      (Or.inr (Or.inl ⟨hLen,screenGood_D hn hb' (by decide) hgood⟩))
  · have hNo6:screenHits A B H 6=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨hRel,hLen⟩:=screenHits_sound hu
      have hnu:∃i,u i≠0:=by by_contra! H;simp[relationLength,H] at hLen
      have H:=hk.2.2 u hRel hnu
      omega
    have hmem:k∈screenHits A B H 8:=screenHits_complete hk.1 h8
    have hNon:(screenHits A B H 8).isEmpty=false:=List.isEmpty_eq_false_iff_exists_mem.mpr ⟨k,hmem⟩
    rw[hNo6,hNon] at hc
    simp only[List.isEmpty_nil,Bool.not_true,Bool.not_false,if_false,if_true] at hc
    obtain ⟨u,hu,hgood⟩:=List.any_eq_true.mp hc
    obtain ⟨hRel,hLen⟩:=screenHits_sound hu
    have hnu:∃i,u i≠0:=by by_contra! H;simp[relationLength,H] at hLen
    have hu':shortestAffineRelation (fourTuple A B H) u:=⟨hRel,hnu,fun v hv hn=>by rw[hLen,←h8];exact hk.2.2 v hv hn⟩
    obtain ⟨B',hb'⟩:=shortest_completes_basis hb hu'
    exact actual_distinct_coarse_threshold hn hu' hb' hd
      (Or.inr (Or.inr ⟨hLen,screenGood_D hn hb' (by decide) hgood⟩))

end
end R533.Actual
