module
public import R587.ActualCornerFreeCentered
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem actualCorner_block_product (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))
    (w:List (ℕ×CornerType Q))(hne:w≠[])
    (hw:freeReducedWord (actualCornerTrace τ Q hTr₀) (actualCornerRadialAlgebra Q U t) w):
    ((freeWordValue w:CornerType Q):A)∈(cornerBlockSpan Q.val U t (w.head hne).1 (w.getLast hne).1).topologicalClosure:=by
  induction w with
  | nil=>contradiction
  | cons a w ih=>
    have ha:=hw.1 a (by simp)
    have ha':(a.2:A)∈(cornerBlockSpan Q.val U t a.1 a.1).topologicalClosure:=
      actualCornerRadialAlgebra_centered_mem τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh a.1 ha.1 ha.2
    cases w with
    | nil=>simpa [freeWordValue] using ha'
    | cons b v=>
      have hTail:freeReducedWord (actualCornerTrace τ Q hTr₀) (actualCornerRadialAlgebra Q U t) (b::v):=
        ⟨fun x hx=>hw.1 x (List.mem_cons_of_mem _ hx),hw.2.tail⟩
      have H:=ih (by simp) hTail
      have hSep:a.1≠b.1:=(List.isChain_cons_cons.mp hw.2).1
      have H':(a.2:A)*((freeWordValue (b::v):CornerType Q):A)∈
          (cornerBlockSpan Q.val U t a.1 ((b::v).getLast (by simp)).1).topologicalClosure:=
        cornerBlockClosure_mul Q.val Q.idem U t hSep ha' H
      exact H'

/-- The actual joint free independence of the normalized radial elements
in the faithful C*-corner. The centered polynomial and all closed algebra
elements are covered; no alternating moment assumption on the corner. -/
theorem actual_corner_free_family (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i)):
    FreeFamily (actualCornerTrace τ Q hTr₀) (actualCornerRadialAlgebra Q U t):=by
  intro w hne hw
  have H:=actualCorner_block_product τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh w hne hw
  have hz:=cornerBlockClosure_trace_zero τ F hF Q.val hQ hTr Q.idem U hU hh _ _ H
  change actualCornerComplexTraceCLM τ Q _=0
  rw [actualCornerComplexTraceCLM_apply,hz,smul_zero]

end R587
