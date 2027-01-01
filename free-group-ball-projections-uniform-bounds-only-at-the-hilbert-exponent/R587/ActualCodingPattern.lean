module
public import R587.PublicPaperVocabulary
public import R587.ActualCodingGoodBounds
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}

-- R587.PaperGenerator.CodingSkeleton is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.patternOfGaps is defined in the literal public mathematical vocabulary.

theorem patternOfGaps_d (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter):
    (patternOfGaps (k:=k) d U g).d=d:=by
  induction d with
  | zero=>rfl
  | succ m ih=>simp [patternOfGaps,GapPattern.d,ih]

theorem patternOfGaps_gaps (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter):
    (patternOfGaps (k:=k) d U g).gaps=List.ofFn (fun i=>baseWord (g i)):=by
  induction d with
  | zero=>
    simp [patternOfGaps,GapPattern.gaps,List.ofFn_succ]
  | succ m ih=>
    rw [patternOfGaps,GapPattern.gaps,ih]
    conv_rhs => rw [List.ofFn_succ]

theorem patternOfGaps_valid (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter):
    (patternOfGaps (k:=k) d U g).validGaps:=by
  intro w hw
  rw [patternOfGaps_gaps] at hw
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw
  exact ⟨baseWord_base _,baseWord_clean _⟩

def isolatedLengthReal (n k:ℕ)(g:FreeGroup TargetLetter):ℝ:=
  isolatedGapLength (baseWord (n:=n) (k:=k) g)

theorem isolatedLengthReal_nonneg (g:FreeGroup TargetLetter):
    0 ≤ isolatedLengthReal n k g:=by unfold isolatedLengthReal;positivity

theorem isolatedLengthReal_le (g:FreeGroup TargetLetter):
    isolatedLengthReal n k g ≤ 7*g.norm:=by
  unfold isolatedLengthReal
  exact_mod_cast isolatedBaseGapLength_le (n:=n) (k:=k) g

theorem isolatedLengthReal_one:isolatedLengthReal n k (1:FreeGroup TargetLetter)=0:=by
  unfold isolatedLengthReal baseWord
  rw [FreeGroup.toWord_one,List.map_nil,isolatedGapLength_nil]
  norm_num

theorem patternOfGaps_isolated_sum (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter):
    (((patternOfGaps (k:=k) d U g).gaps.map isolatedGapLength).sum:ℝ)=
      ∑i:Fin (d+1),isolatedLengthReal n k (g i):=by
  rw [patternOfGaps_gaps,List.map_ofFn,List.sum_ofFn]
  simp [isolatedLengthReal]

theorem patternOfGaps_baseWord_nil (g:FreeGroup TargetLetter):
    baseWord (n:=n) (k:=k) g=[]↔g=1:=by
  rw [baseWord,List.map_eq_nil_iff,FreeGroup.toWord_eq_nil_iff]

-- R587.PaperGenerator.skeletonValid is defined in the literal public mathematical vocabulary.

theorem baseWord_head_category (g:FreeGroup TargetLetter)(a:PaperGenerator n k×Bool)
    (ha:a∈(baseWord g).head?):a.1.category ≤ 1:=
  baseWord_base g a (List.mem_of_mem_head? ha)

theorem baseWord_last_category (g:FreeGroup TargetLetter)(a:PaperGenerator n k×Bool)
    (ha:a∈(baseWord g).getLast?):a.1.category ≤ 1:=
  baseWord_base g a (List.mem_of_mem_getLast? ha)

theorem patternOfGaps_first (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter)
    (a:PaperGenerator n k×Bool)(ha:a∈(patternOfGaps d U g).word.head?):
    a.1.category ≤ 1 ∨ (∃i:Fin d,i.val=0∧g 0=1∧a=(u (U i).1,(U i).2)):=by
  cases d with
  | zero=>
    exact Or.inl (baseWord_head_category (g 0) a (by simpa [patternOfGaps,GapPattern.word,GapPattern.blocks] using ha))
  | succ d=>
    have h:(patternOfGaps (k:=k) (d+1) U g).word=
        baseWord (g 0)++[(u (U 0).1,(U 0).2)]++(patternOfGaps (k:=k) d (fun i=>U i.succ) (fun i=>g i.succ)).word:=by
      simp [patternOfGaps,GapPattern.word,GapPattern.blocks,List.append_assoc]
    rw [h] at ha
    by_cases hg:g 0=1
    · have hnil:baseWord (n:=n) (k:=k) (g 0)=[]:=(patternOfGaps_baseWord_nil _).mpr hg
      rw [hnil,List.nil_append] at ha
      have hae:a=(u (U 0).1,(U 0).2):=by simpa using (Option.mem_some_iff.mp ha).symm
      exact Or.inr ⟨0,rfl,hg,hae⟩
    · have hne:baseWord (n:=n) (k:=k) (g 0) ≠ []:=fun hnil=>hg ((patternOfGaps_baseWord_nil _).mp hnil)
      rw [List.append_assoc,List.head?_append_of_ne_nil _ hne] at ha
      exact Or.inl (baseWord_head_category (g 0) a ha)

theorem patternOfGaps_clean (d:ℕ)(U:Fin d → Fin n×Bool)(g:Fin (d+1) → FreeGroup TargetLetter)
    (hv:skeletonValid d U g):
    cleanWord (patternOfGaps (k:=k) d U g).word:=by
  induction d with
  | zero=>simpa [patternOfGaps,GapPattern.word,GapPattern.blocks] using baseWord_clean (n:=n) (k:=k) (g 0)
  | succ m ih=>
    have hv':skeletonValid m (fun i=>U i.succ) (fun i=>g i.succ):=by
      intro i j hij he
      apply hv i.succ j.succ (by simp;omega) he
    have ht:=ih (fun i=>U i.succ) (fun i=>g i.succ) hv'
    have he:(patternOfGaps (k:=k) (m+1) U g).word=
        baseWord (g 0)++[(u (U 0).1,(U 0).2)]++(patternOfGaps (k:=k) m (fun i=>U i.succ) (fun i=>g i.succ)).word:=by
      simp [patternOfGaps,GapPattern.word,GapPattern.blocks,List.append_assoc]
    rw [he,List.append_assoc]
    apply cleanWord_append (baseWord_clean _) (cleanWord_append (List.IsChain.singleton _) ht ?_) ?_
    · intro a ha b hb H
      have ha':a=(u (U 0).1,(U 0).2):=by simpa using (Option.mem_some_iff.mp ha).symm
      obtain h|⟨i,hi,hg,hh⟩:=patternOfGaps_first m (fun i=>U i.succ) (fun i=>g i.succ) b hb
      · rw [ha'] at H
        have H':b.1.category=2:=by rw [H];rfl
        omega
      · rw [ha',hh] at H
        have hU:U i.succ=flipLetter (U 0):=by
          rcases h₀:U 0 with ⟨u₀,s₀⟩
          rcases hᵢ:U i.succ with ⟨uᵢ,sᵢ⟩
          rw [hᵢ] at H
          simp [flipLetter] at H ⊢
          simpa [h₀] using H
        have Hbad:=hv 0 i.succ (by simp;omega) hU
        apply Hbad
        have heq:i.succ.castSucc=(0:Fin (m+1)).succ:=Fin.ext (by simp;omega)
        simpa [heq] using hg
    · intro a ha b hb H
      have ha':a.1.category ≤ 1:=baseWord_last_category (g 0) a ha
      have hb':b=(u (U 0).1,(U 0).2):=by simpa using (Option.mem_some_iff.mp hb).symm
      rw [hb'] at H
      have hcat:=congrArg (fun p:PaperGenerator n k×Bool=>p.1.category) H
      change 2=a.1.category at hcat
      omega

end PaperGenerator
end R587
