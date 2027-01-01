module
public import R587.ActualCornerTokenProduct
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem cornerTokenWord_right (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A)(t:ℝ)(w:List CornerToken):
    cornerTokenWord Q U t w*Q=cornerTokenWord Q U t w:=by
  cases w with
  | nil=>exact hQ
  | cons a w=>rw [cornerTokenWord,mul_assoc _ Q Q,hQ]

theorem cornerTokenWord_left (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A)(t:ℝ)(w:List CornerToken):
    Q*cornerTokenWord Q U t w=cornerTokenWord Q U t w:=by
  cases w with
  | nil=>exact hQ
  | cons a w=>rw [cornerTokenWord,←mul_assoc,←mul_assoc,←mul_assoc,hQ]

theorem cornerTokenTail_append (Q:A)(U:ℕ→unitary A)(t:ℝ)(a b:CornerToken)(u v:List CornerToken):
    cornerTokenTail Q U t a (u++b::v)=cornerTokenTail Q U t a u*
      cornerTokenGap Q t ((a::u).getLast (by simp)) b*
      cornerLetterValue (Q-t•1) U (cornerTokenLetter b)*cornerTokenTail Q U t b v:=by
  induction u generalizing a with
  | nil=>simp [cornerTokenTail]
  | cons d u ih=>
    rw [List.cons_append,cornerTokenTail,ih,cornerTokenTail]
    simp [mul_assoc]

theorem cornerTokenWord_concat (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A)(t:ℝ)
    (a b:CornerToken)(u v:List CornerToken)(hSep:((a::u).getLast (by simp)).1≠b.1):
    cornerTokenWord Q U t (a::u)*cornerTokenWord Q U t (b::v)=cornerTokenWord Q U t ((a::u)++(b::v)):=by
  rw [List.cons_append,cornerTokenWord,cornerTokenWord,cornerTokenWord,cornerTokenTail_append]
  have hg:cornerTokenGap Q t ((a::u).getLast (by simp)) b=Q:=by
    unfold cornerTokenGap
    rw [if_neg (fun h=>hSep h.1)]
  rw [hg]
  simp only [mul_assoc]
  -- Two copies of the boundary projection collapse.
  rw [←mul_assoc Q Q,hQ]

def cornerBlockSet (Q:A)(U:ℕ→unitary A)(t:ℝ)(i j:ℕ):Set A:=
  {x|∃w:List CornerToken,∃hw:w≠[],(w.head hw).1=i∧(w.getLast hw).1=j∧cornerTokenWord Q U t w=x}

def cornerBlockSpan (Q:A)(U:ℕ→unitary A)(t:ℝ)(i j:ℕ):Submodule ℂ A:=
  Submodule.span ℂ (cornerBlockSet Q U t i j)

theorem cornerBlockSpan_mul (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A)(t:ℝ){i j k l:ℕ}(hSep:j≠k)
    {x y:A}(hx:x∈cornerBlockSpan Q U t i j)(hy:y∈cornerBlockSpan Q U t k l):
    x*y∈cornerBlockSpan Q U t i l:=by
  change x∈Submodule.span ℂ (cornerBlockSet Q U t i j) at hx
  change y∈Submodule.span ℂ (cornerBlockSet Q U t k l) at hy
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy=>
    obtain ⟨u,hu,hi,hj,rfl⟩:=hx
    obtain ⟨v,hv,hk,hl,rfl⟩:=hy
    cases u with
    | nil=>contradiction
    | cons a u=>
      cases v with
      | nil=>contradiction
      | cons b v=>
        apply Submodule.subset_span
        refine ⟨(a::u)++(b::v),by simp,?_,?_,?_⟩
        · exact hi
        · simpa using hl
        · rw [cornerTokenWord_concat Q hQ U t a b u v]
          exact fun H=>hSep (hj.symm.trans (H.trans hk))
  | zero_left=>simp
  | zero_right=>simp
  | add_left x x' y hx hx' hy ih ih'=>rw [add_mul];exact (cornerBlockSpan Q U t i l).add_mem ih ih'
  | add_right x y y' hx hy hy' ih ih'=>rw [mul_add];exact (cornerBlockSpan Q U t i l).add_mem ih ih'
  | smul_left c x y hx hy ih=>rw [smul_mul_assoc];exact (cornerBlockSpan Q U t i l).smul_mem c ih
  | smul_right c x y hx hy ih=>rw [mul_smul_comm];exact (cornerBlockSpan Q U t i l).smul_mem c ih

theorem cornerBlockSpan_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:A){t:ℝ}(hQ:Q∈F 0)(hTr:τ.complexTrace Q=t)(hQ2:Q*Q=Q)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (i j:ℕ){x:A}(hx:x∈cornerBlockSpan Q U t i j):
    τ.complexTrace x=0:=by
  change x∈Submodule.span ℂ (cornerBlockSet Q U t i j) at hx
  induction hx using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨w,hw,h₁,h₂,rfl⟩:=hx
    cases w with
    | nil=>contradiction
    | cons a w=>exact actual_corner_token_trace_zero τ F hF Q hQ hTr hQ2 U hU hh a w
  | zero=>simp
  | add x y _ _ hx hy=>simp [hx,hy]
  | smul c x _ hx=>simp [hx]

theorem cornerChebP_block (Q:A)(hQ:Q*Q=Q)(U:ℕ→unitary A){t:ℝ}(ht:0<t)(ht2:t<2)(i m:ℕ):
    cornerChebP Q (cornerRadial Q (cornerOrient U i) t) t (m+1)∈cornerBlockSpan Q U t i i:=by
  have hu₁:cornerOrient U i false*cornerOrient U i true=1:=(U i).property.2
  have hu₂:cornerOrient U i true*cornerOrient U i false=1:=(U i).property.1
  rw [cornerChebP_expansion Q _ ht ht2 hQ hu₁ hu₂]
  apply (cornerBlockSpan Q U t i i).smul_mem
  apply (cornerBlockSpan Q U t i i).list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
  rw [←cornerTokenWord_same]
  apply Submodule.subset_span
  have hw':w≠[]:=by intro h;rw [h] at hw;have H:0=m+1:=(allCornerSigns_mem _ []).mp hw;omega
  refine ⟨w.map (fun b=>(i,b)),by simpa using hw',?_,?_,rfl⟩
  · rw [List.head_map]
  · rw [List.getLast_map]

end R587
