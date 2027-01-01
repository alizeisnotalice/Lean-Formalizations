module
public import R604.ActualRationalSturmInfinitySigns

@[expose] public section
namespace R604
open Polynomial SignType Set List
noncomputable section

def allThomSigns:List ThomSign:=[.zero,.positive,.negative]

theorem thomSignValue_surjective (s:SignType):∃t∈allThomSigns,thomSignValue t=s:=by
  cases s
  · exact ⟨.zero,by simp [allThomSigns],rfl⟩
  · exact ⟨.negative,by simp [allThomSigns],rfl⟩
  · exact ⟨.positive,by simp [allThomSigns],rfl⟩

abbrev InfinitySignBranch (n:ℕ):=SAExpr n×List SignType

def rationalInfinityPatterns {n:ℕ}(negative:Bool):List (ParameterRationalPolynomial n)→List (InfinitySignBranch n)
  | []=>[(.truth,[])]
  | p::ps=>allThomSigns.flatMap (fun s=>
      (rationalInfinityPatterns negative ps).map (fun b=>
        (.conj (rationalInfinitySignExpr p negative s) b.1,thomSignValue s::b.2)))

theorem rationalInfinityPatterns_sound {n:ℕ}(negative:Bool)(P:List (ParameterRationalPolynomial n))
    (x:Ambient n)(b:InfinitySignBranch n)(hb:b∈rationalInfinityPatterns negative P)
    (hx:b.1.holds x):
    b.2=P.map (fun p=>sign (rationalInfinityValue (p.value x) negative)):=by
  induction P generalizing b with
  | nil=>have he:b=(SAExpr.truth,[] ):=by simpa [rationalInfinityPatterns] using hb
         rw [he];rfl
  | cons p ps ih=>
    simp only [rationalInfinityPatterns,List.mem_flatMap,List.mem_map] at hb
    obtain ⟨s,hs,b',hb',rfl⟩:=hb
    change (rationalInfinitySignExpr p negative s).holds x∧b'.1.holds x at hx
    have h:=(rationalInfinitySignExpr_exact p negative s x).mp hx.1
    simp only [List.map_cons]
    rw [←h.2.2,ih _ hb' hx.2]

theorem rationalInfinityPatterns_complete {n:ℕ}(negative:Bool)(P:List (ParameterRationalPolynomial n))
    (x:Ambient n)(hP:∀p∈P,p.valid x∧p.value x≠0):
    ∃b∈rationalInfinityPatterns negative P,b.1.holds x∧
      b.2=P.map (fun p=>sign (rationalInfinityValue (p.value x) negative)):=by
  induction P with
  | nil=>exact ⟨(.truth,[]),by simp [rationalInfinityPatterns],trivial,rfl⟩
  | cons p ps ih=>
    obtain ⟨s,hs,he⟩:=thomSignValue_surjective (sign (rationalInfinityValue (p.value x) negative))
    obtain ⟨b,hb,hx,hv⟩:=ih (fun q hq=>hP q (by simp [hq]))
    refine ⟨(.conj (rationalInfinitySignExpr p negative s) b.1,thomSignValue s::b.2),?_,?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
    · exact ⟨(rationalInfinitySignExpr_exact p negative s x).mpr
        ⟨(hP p (by simp)).1,(hP p (by simp)).2,he.symm⟩,hx⟩
    · simp [he,hv]

end
end R604
