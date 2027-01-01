module
public import R587.ActualIndexedProjectionSumNorm
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {I:Type}

def labelConjugate (U:I→unitary A)(Z:A)(i:I):A:=(U i:A)*Z*star (U i:A)

def labelConjugateTail (U:I→unitary A)(Z:A)(i:I):List I→List (ℕ×A)
  | []=>[(0,Z),(1,star (U i:A))]
  | j::w=>(0,Z)::(1,star (U i:A)*(U j:A))::labelConjugateTail U Z j w

theorem labelConjugateTail_value (U:I→unitary A)(Z:A)(i:I)(w:List I):
    freeWordValue (labelConjugateTail U Z i w)=Z*star (U i:A)*(w.map (labelConjugate U Z)).prod:=by
  induction w generalizing i with
  | nil=>simp [labelConjugateTail,freeWordValue]
  | cons j w ih=>
    change Z*((star (U i:A)*(U j:A))*freeWordValue (labelConjugateTail U Z j w))=_
    rw [ih]
    simp only [List.map_cons,List.prod_cons,labelConjugate]
    simp only [mul_assoc]

theorem labelConjugateTail_chain (U:I→unitary A)(Z:A)(i:I)(w:List I):
    ((labelConjugateTail U Z i w).map Prod.fst).IsChain (·≠·) ∧
      ((labelConjugateTail U Z i w).map Prod.fst).head?=some 0:=by
  induction w generalizing i with
  | nil=>simp [labelConjugateTail,List.isChain_cons]
  | cons j w ih=>
    obtain ⟨hc,hh⟩:=ih j
    constructor
    · simp only [labelConjugateTail,List.map_cons,List.isChain_cons]
      refine ⟨?_,?_,hc⟩
      · simp
      · intro y hy
        rw [hh] at hy
        have he:0=y:=by simpa using hy
        omega
    · rfl

theorem labelConjugateTail_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (U:I→unitary A)(Z:A)(hZ:Z∈F 0)(hz:τ.complexTrace Z=0)
    (hU:∀i,(U i:A)∈F 1)(hu:∀i,τ.complexTrace (U i:A)=0)
    (hPair:∀i j,i≠j→τ.complexTrace (star (U i:A)*(U j:A))=0)
    (i:I)(w:List I)(hw:(i::w).IsChain (·≠·)):
    ∀a∈labelConjugateTail U Z i w,a.2∈F a.1∧τ.complexTrace a.2=0:=by
  induction w generalizing i with
  | nil=>
    intro a ha
    simp only [labelConjugateTail,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨hZ,hz⟩
    · exact ⟨(F 1).star_mem' (hU i),by rw [τ.star_eq,hu,star_zero]⟩
  | cons j w ih=>
    intro a ha
    simp only [labelConjugateTail,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact ⟨hZ,hz⟩
    · exact ⟨(F 1).mul_mem ((F 1).star_mem' (hU i)) (hU j),hPair i j (List.isChain_cons_cons.mp hw).1⟩
    · exact ih j hw.tail a ha

theorem actual_label_conjugate_word_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(U:I→unitary A)(Z:A)(hZ:Z∈F 0)(hz:τ.complexTrace Z=0)
    (hU:∀i,(U i:A)∈F 1)(hu:∀i,τ.complexTrace (U i:A)=0)
    (hPair:∀i j,i≠j→τ.complexTrace (star (U i:A)*(U j:A))=0)
    (w:List I)(hw:w.IsChain (·≠·))(hne:w≠[]):
    τ.complexTrace (w.map (labelConjugate U Z)).prod=0:=by
  cases w with
  | nil=>contradiction
  | cons i w=>
    let L:List (ℕ×A):=(1,(U i:A))::labelConjugateTail U Z i w
    have hC:=labelConjugateTail_chain U Z i w
    have hRed:freeReducedWord τ F L:=by
      constructor
      · intro a ha
        change a∈(1,(U i:A))::labelConjugateTail U Z i w at ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨hU i,hu i⟩
        · exact labelConjugateTail_centered τ F U Z hZ hz hU hu hPair i w hw a ha
      · apply (List.isChain_map Prod.fst).mp
        change (1::(labelConjugateTail U Z i w).map Prod.fst).IsChain (·≠·)
        apply List.isChain_cons.mpr
        refine ⟨?_,hC.1⟩
        intro y hy
        rw [hC.2] at hy
        have he:0=y:=by simpa using hy
        omega
    have H:=hF L (by simp [L]) hRed
    change τ.complexTrace ((U i:A)*freeWordValue (labelConjugateTail U Z i w))=0 at H
    rw [labelConjugateTail_value] at H
    simpa only [List.map_cons,List.prod_cons,labelConjugate,mul_assoc] using H

end R587
