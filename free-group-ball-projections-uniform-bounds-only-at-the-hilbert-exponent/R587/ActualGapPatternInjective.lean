module
public import R587.ActualPaperGroupFactors
public import R587.ActualCodingPattern
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}

theorem baseWord_injective:Function.Injective (baseWord (n:=n) (k:=k)):=by
  intro g h hg
  have H: (paperBaseMap n k g).toWord=(paperBaseMap n k h).toWord:=by rw [paperBaseMap_word,paperBaseMap_word,hg]
  exact paperBaseMap_injective (FreeGroup.toWord_injective H)

def baseTest (a:PaperGenerator n k×Bool):Bool:=decide (a.1.category≤1)

theorem takeBase_append (a b:PaperWord n k)(ha:IsBaseWord a)
    (hb:∀x∈b.head?,baseTest x=false):
    (a++b).takeWhile baseTest=a:=by
  induction a with
  | nil=>
    cases b with
    | nil=>rfl
    | cons x b=>simp [List.takeWhile_cons,hb x (by simp)]
  | cons x a ih=>
    have h:baseTest x=true:=by simp [baseTest,ha x (by simp)]
    simp only [List.cons_append,List.takeWhile_cons,h,if_true]
    congr 1
    exact ih (fun y hy=>ha y (List.mem_cons_of_mem _ hy))

theorem dropBase_append (a b:PaperWord n k)(ha:IsBaseWord a)
    (hb:∀x∈b.head?,baseTest x=false):
    (a++b).dropWhile baseTest=b:=by
  induction a with
  | nil=>
    cases b with
    | nil=>rfl
    | cons x b=>simp [List.dropWhile_cons,hb x (by simp)]
  | cons x a ih=>
    have h:baseTest x=true:=by simp [baseTest,ha x (by simp)]
    simp only [List.cons_append,List.dropWhile_cons,h,if_true]
    exact ih (fun y hy=>ha y (List.mem_cons_of_mem _ hy))

theorem GapPattern.word_injective_valid {p q:GapPattern n k}(hp:p.validGaps)(hq:q.validGaps)
    (h:p.word=q.word):p=q:=by
  induction p generalizing q with
  | last a=>
    cases q with
    | last b=>exact congrArg GapPattern.last (by simpa [GapPattern.word,GapPattern.blocks] using h)
    | next b i s q=>
      have hB:IsBaseWord b:=(hq b (by simp [GapPattern.gaps])).1
      have hA:IsBaseWord a:=(hp a (by simp [GapPattern.gaps])).1
      have hE:a=b++(u i,s)::q.word:=by simpa [GapPattern.word,GapPattern.blocks] using h
      have H:=hA (u i,s) (by rw [hE];simp)
      simp [category] at H
  | next a i s p ih=>
    cases q with
    | last b=>
      have hB:IsBaseWord b:=(hq b (by simp [GapPattern.gaps])).1
      have hE:a++(u i,s)::p.word=b:=by simpa [GapPattern.word,GapPattern.blocks] using h
      have H:=hB (u i,s) (by rw [←hE];simp)
      simp [category] at H
    | next b j t q=>
      have hA:IsBaseWord a:=(hp a (by simp [GapPattern.gaps])).1
      have hB:IsBaseWord b:=(hq b (by simp [GapPattern.gaps])).1
      have hE:a++(u i,s)::p.word=b++(u j,t)::q.word:=by simpa [GapPattern.word,GapPattern.blocks] using h
      have hTA:=takeBase_append a ((u i,s)::p.word) hA (by intro x hx;have H:=Option.mem_some_iff.mp hx;rw [←H];simp [baseTest,category])
      have hTB:=takeBase_append b ((u j,t)::q.word) hB (by intro x hx;have H:=Option.mem_some_iff.mp hx;rw [←H];simp [baseTest,category])
      rw [hE,hTB] at hTA
      have ha:b=a:=hTA
      subst b
      have hTail:(u i,s)::p.word=(u j,t)::q.word:=by
        have H:=congrArg (fun l:PaperWord n k=>l.drop a.length) hE
        simpa using H
      obtain ⟨hI,hQ⟩:=List.cons.inj hTail
      obtain ⟨hij,hst⟩:=Prod.mk.inj hI
      have he:i=j:=PaperGenerator.u.inj hij
      subst j;subst t
      have hpeq:=ih (fun c hc=>hp c (by simp [GapPattern.gaps,hc])) (fun c hc=>hq c (by simp [GapPattern.gaps,hc])) hQ
      rw [hpeq]

theorem patternOfGaps_fixed_injective (d:ℕ)(U:Fin d→Fin n×Bool)(g h:Fin (d+1)→FreeRankTwo)
    (he:(patternOfGaps (k:=k) d U g).word=(patternOfGaps d U h).word):g=h:=by
  have H:=GapPattern.word_injective_valid (patternOfGaps_valid d U g) (patternOfGaps_valid d U h) he
  have G:=congrArg GapPattern.gaps H
  rw [patternOfGaps_gaps,patternOfGaps_gaps] at G
  have hg:=List.ofFn_injective G
  funext j
  exact baseWord_injective (congrFun hg j)

theorem patternOfGaps_group_injective (d:ℕ)(U:Fin d→Fin n×Bool)(g h:Fin (d+1)→FreeRankTwo)
    (hg:skeletonValid d U g)(hh:skeletonValid d U h)
    (he:FreeGroup.mk (patternOfGaps (k:=k) d U g).word=FreeGroup.mk (patternOfGaps d U h).word):g=h:=by
  have H:=congrArg FreeGroup.toWord he
  simp only [FreeGroup.toWord_mk,cleanWord_reduce _ (patternOfGaps_clean d U g hg),cleanWord_reduce _ (patternOfGaps_clean d U h hh)] at H
  exact patternOfGaps_fixed_injective d U g h H

end PaperGenerator
end R587
