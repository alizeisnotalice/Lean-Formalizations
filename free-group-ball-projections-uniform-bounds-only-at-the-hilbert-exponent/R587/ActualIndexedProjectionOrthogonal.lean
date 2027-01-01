module
public import R587.ActualIndexedProjectionWords
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeProjection_reverse_chain {w:List I}(hw:w.IsChain (·≠·)):
    w.reverse.IsChain (·≠·):=List.isChain_reverse.mpr (hw.imp (fun _ _ h=>Ne.symm h))

theorem freeProjectionWord_inner (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (u v:List I)(hu:u.IsChain (·≠·))(hv:v.IsChain (·≠·)):
    τ.complexTrace (star (freeProjectionWord Q t u)*freeProjectionWord Q t v)=
      if u=v then ((t*(1-t):ℝ):ℂ)^u.length else 0:=by
  induction u generalizing v with
  | nil=>
    cases v with
    | nil=>simp [freeProjectionWord,τ.normalized]
    | cons j v=>
      rw [if_neg (by simp)]
      simp only [freeProjectionWord, List.map_nil,List.prod_nil,star_one,one_mul]
      exact freeProjectionWord_trace τ F hF Q hMem hTr (j::v) hv (by simp)
  | cons i u ih=>
    cases v with
    | nil=>
      simp only [freeProjectionWord, List.map_nil,List.prod_nil,mul_one,List.cons_ne_nil,if_false]
      rw [τ.star_eq]
      rw [show τ.complexTrace ((List.map (freeProjectionCenter Q t) (i::u)).prod)=0 from freeProjectionWord_trace τ F hF Q hMem hTr (i::u) hu (by simp),star_zero]
    | cons j v=>
      by_cases hij:i=j
      · subst j
        have hchain:((i::u).reverse++v).IsChain (·≠·):=
          (freeProjection_reverse_chain hu).append hv.tail (by
            intro x hx y hy
            have he:i=x:=by simpa using hx
            subst x
            exact hv.rel_head? hy)
        have hzero:τ.complexTrace (star (freeProjectionWord Q t u)*
            (freeProjectionCenter Q t i*freeProjectionWord Q t v))=0:=by
          have H:=freeProjectionWord_trace τ F hF Q hMem hTr _ hchain (by simp)
          rw [freeProjectionWord_append,←freeProjectionWord_adj Q hS] at H
          rw [freeProjectionWord_cons,star_mul,freeProjectionCenter_star Q hS] at H
          simpa only [mul_assoc] using H
        have he:star (freeProjectionWord Q t (i::u))*freeProjectionWord Q t (i::v)=
            star (freeProjectionWord Q t u)*(freeProjectionCenter Q t i*freeProjectionCenter Q t i)*freeProjectionWord Q t v:=by
          rw [freeProjectionWord_cons,freeProjectionWord_cons,star_mul,freeProjectionCenter_star Q hS]
          simp [mul_assoc]
        rw [he,freeProjectionCenter_square Q hQ]
        simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,map_add,mul_one,mul_assoc]
        have hMap(c:ℝ)(x:A):τ.complexTrace (c•x)=c•τ.complexTrace x:=τ.complexTrace.toLinearMap.map_smul_of_tower c x
        rw [hMap,hMap,hzero,smul_zero,zero_add]
        have H:=ih v hu.tail hv.tail
        rw [H]
        by_cases huv:u=v
        · subst v;simp [pow_succ,mul_comm,Complex.real_smul]
        · simp [huv]
      · have hchain:((i::u).reverse++(j::v)).IsChain (·≠·):=
          (freeProjection_reverse_chain hu).append hv (by
            intro x hx y hy
            have he:i=x:=by simpa using hx
            have he':j=y:=by simpa using hy
            rw [←he,←he'];exact hij)
        have H:=freeProjectionWord_trace τ F hF Q hMem hTr _ hchain (by simp)
        rw [freeProjectionWord_append,←freeProjectionWord_adj Q hS] at H
        rw [H,if_neg (fun h=>hij (List.cons.inj h).1)]

end R587.IndexedProjection
