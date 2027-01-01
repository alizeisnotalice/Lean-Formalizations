module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualCornerTokenTrace
public import R587.ActualCornerChebyshev
public import R587.ActualCornerTrace
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- Exact definition is in OriginalScopeWordVocabulary.

theorem cornerOrient_letter (Z:A)(U:ℕ→unitary A)(a:CornerToken):
    cornerLetterValue Z U (cornerTokenLetter a)=cornerOrient U a.1 a.2:=by
  obtain ⟨i,s⟩:=a
  cases s <;> rfl

theorem cornerTokenGap_same (Q:A)(t:ℝ)(i:ℕ)(s s':Bool):
    cornerTokenGap Q t (i,s) (i,s')=cornerGap Q t s s':=by
  unfold cornerTokenGap cornerGap
  by_cases h:s=s' <;> simp [h]

theorem cornerTokenTail_same (Q:A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ)(s:Bool)(w:List Bool):
    cornerTokenTail Q U t (i,s) (w.map (fun b=>(i,b)))*Q=
      cornerWordTail Q (cornerOrient U i) t s w:=by
  induction w generalizing s with
  | nil=>simp [cornerTokenTail,cornerWordTail]
  | cons b w ih=>
    rw [List.map_cons,cornerTokenTail,cornerWordTail,cornerTokenGap_same,cornerOrient_letter,mul_assoc _ _ Q,ih]

theorem cornerTokenWord_same (Q:A)(U:ℕ→unitary A)(t:ℝ)(i:ℕ)(w:List Bool):
    cornerTokenWord Q U t (w.map (fun b=>(i,b)))=cornerWord Q (cornerOrient U i) t w:=by
  cases w with
  | nil=>rfl
  | cons b w=>
    rw [List.map_cons,cornerTokenWord,cornerWord,cornerOrient_letter,mul_assoc _ _ Q,cornerTokenTail_same]

theorem actual_corner_word_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)(hQ2:Q*Q=Q)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (i:ℕ)(w:List Bool)(hne:w≠[]):
    τ.complexTrace (cornerWord Q (cornerOrient U i) t w)=0:=by
  rw [←cornerTokenWord_same]
  cases w with
  | nil=>contradiction
  | cons a w=>exact actual_corner_token_trace_zero τ F hF Q hQ hTr hQ2 U hU hh (i,a) _

theorem actual_corner_cheb_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(ht:0<t)(ht2:t<2)(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)(hQ2:Q*Q=Q)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (i m:ℕ):
    τ.complexTrace (cornerChebP Q (cornerRadial Q (cornerOrient U i) t) t (m+1))=0:=by
  have hu₁:cornerOrient U i false*cornerOrient U i true=1:=(U i).property.2
  have hu₂:cornerOrient U i true*cornerOrient U i false=1:=(U i).property.1
  rw [cornerChebP_expansion Q _ ht ht2 hQ2 hu₁ hu₂]
  have hMap(c:ℝ)(x:A):τ.complexTrace (c•x)=c•τ.complexTrace x:=τ.complexTrace.toLinearMap.map_smul_of_tower c x
  rw [hMap]
  suffices H:τ.complexTrace ((allCornerSigns (m+1)).map (cornerWord Q (cornerOrient U i) t)).sum=0 by rw [H,smul_zero]
  rw [map_list_sum,List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
  exact actual_corner_word_trace_zero τ F hF Q hQ hTr hQ2 U hU hh i w (by intro he;rw [he] at hw;have H:0=m+1:=(allCornerSigns_mem _ []).mp hw;omega)

end R587
