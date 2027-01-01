module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualCornerRunReduction
public import R587.ActualUnitaryCircleCFC
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- Exact definition is in OriginalScopeWordVocabulary.

-- Exact definition is in OriginalScopeWordVocabulary.

def cornerRunWord (Z:A)(U:ℕ→unitary A)(w:List (CornerLetter×ℕ)):List (ℕ×A):=
  w.map (fun p=>(p.1.key,(cornerLetterValue Z U p.1)^(p.2+1)))

theorem cornerRunWord_prod (Z:A)(U:ℕ→unitary A)(w:List (CornerLetter×ℕ)):
    freeWordValue (cornerRunWord Z U w)=cornerLetterProd Z U (cornerRunExpand w):=by
  induction w with
  | nil=>rfl
  | cons p w ih=>
    obtain ⟨a,m⟩:=p
    unfold freeWordValue at ih ⊢
    rw [cornerRunWord,List.map_cons,List.map_cons,List.prod_cons]
    change (cornerLetterValue Z U a)^(m+1)*(List.map Prod.snd (cornerRunWord Z U w)).prod=_
    rw [ih]
    simp [cornerRunExpand,cornerLetterProd,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate]

theorem cornerRunWord_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (Z:A)(hZ:Z∈F 0)(hZ0:τ.complexTrace Z=0)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hHaar:∀i,TracialHaarUnitary τ (U i))
    (w:List (CornerLetter×ℕ))(hg:∀p∈w,p.1=CornerLetter.gap→p.2=0)
    (hc:((w.map fun p=>p.1.key)).IsChain (·≠·)):
    freeReducedWord τ F (cornerRunWord Z U w):=by
  constructor
  · intro x hx
    obtain ⟨⟨l,m⟩,hp,rfl⟩:=List.mem_map.mp hx
    cases l with
    | gap=>
      have he:m=0:=hg _ hp rfl
      subst m
      simpa [CornerLetter.key,cornerLetterValue] using And.intro hZ hZ0
    | haar i s=>
      cases s
      · change (U i:A)^(m+1)∈F (i+1) ∧ τ.complexTrace ((U i:A)^(m+1))=0
        refine ⟨(F (i+1)).pow_mem (hU i) _,?_⟩
        have H:=hHaar i (((m+1):ℕ):ℤ) (by omega)
        rw [zpow_natCast] at H
        simpa only [SubmonoidClass.coe_pow] using H
      · change ((U i)⁻¹:unitary A).val^(m+1)∈F (i+1) ∧ τ.complexTrace (((U i)⁻¹:unitary A).val^(m+1))=0
        have hUinv:((U i)⁻¹:unitary A).val∈F (i+1):=(F (i+1)).star_mem' (hU i)
        refine ⟨(F (i+1)).pow_mem hUinv _,?_⟩
        have H:=hHaar i (-((m+1:ℕ):ℤ)) (by omega)
        rw [zpow_neg,zpow_natCast,←inv_pow] at H
        simpa only [SubmonoidClass.coe_pow] using H
  · rw [←List.isChain_map Prod.fst]
    simpa [cornerRunWord,List.map_map,Function.comp_def] using hc

theorem actual_corner_allowed_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Z:A)(hZ:Z∈F 0)(hZ0:τ.complexTrace Z=0)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hHaar:∀i,TracialHaarUnitary τ (U i))
    (w:List CornerLetter)(hne:w≠[])(hc:w.IsChain cornerAllowed):
    τ.complexTrace (cornerLetterProd Z U w)=0:=by
  let v:=cornerCompressRuns w
  have hV:cornerRunWord Z U v≠[]:=by
    intro H
    have he:v=[]:=List.map_eq_nil_iff.mp H
    apply hne
    rw [←cornerCompressRuns_expand w]
    change cornerRunExpand v=[]
    rw [he];rfl
  have H:=hF (cornerRunWord Z U v) hV (cornerRunWord_centered τ F Z hZ hZ0 U hU hHaar v
    (cornerCompressRuns_gap_length w hc) (cornerCompressRuns_keys w hc))
  rw [cornerRunWord_prod,show cornerRunExpand v=w from cornerCompressRuns_expand w] at H
  exact H

end R587
