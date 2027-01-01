module
public import R587.ActualCornerSkeletonLaw
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory
open scoped ENNReal
variable {n k:ℕ}

/-- The inherited flag applies only at the initial gap of a suffix.
Every internal and final flag remains the original gapChoice. -/
def gapChoiceFrom (b:Bool)(d:ℕ)(U:Fin d→Fin n×Bool)(j:Fin (d+1)):Bool:=
  if j.val=0 then b else gapChoice d U j

theorem gapChoiceFrom_false (d:ℕ)(U:Fin d→Fin n×Bool)(j:Fin (d+1)):
    gapChoiceFrom false d U j=gapChoice d U j:=by
  unfold gapChoiceFrom
  by_cases h:j.val=0
  · simp [h,gapChoice]
  · simp [h]

theorem gapChoiceFrom_zero (b:Bool)(d:ℕ)(U:Fin d→Fin n×Bool):
    gapChoiceFrom b d U 0=b:=by simp [gapChoiceFrom]

theorem gapChoiceFrom_succ (b:Bool)(d:ℕ)(U:Fin (d+1)→Fin n×Bool)(j:Fin (d+1)):
    gapChoiceFrom b (d+1) U j.succ=
      gapChoiceFrom (nextGapFlag (U 0) (List.ofFn (fun i:Fin d=>U i.succ))) d (fun i=>U i.succ) j:=by
  unfold gapChoiceFrom
  rw [if_neg (by simp)]
  by_cases hj:j.val=0
  · rw [if_pos hj]
    have hj':j=0:=Fin.ext hj
    subst j
    cases d with
    | zero=>simp [gapChoice,nextGapFlag,List.ofFn_zero]
    | succ d=>
      rw [List.ofFn_succ,nextGapFlag]
      unfold gapChoice
      rw [dif_pos (by simp)]
      congr 1
  · rw [if_neg hj]
    unfold gapChoice
    by_cases h:j.val<d
    · rw [dif_pos ⟨by simp,by simp only [Fin.val_succ];omega⟩,dif_pos ⟨by omega,h⟩]
      congr 1
      congr 3 <;> apply Fin.ext <;> simp <;> omega
    · rw [dif_neg (by intro H;apply h;have H':j.val+1<d+1:=H.2;omega),dif_neg (by intro H;exact h H.2)]

theorem gapChoiceFrom_allowed_of_valid (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo)
    (h:skeletonValid d U g):
    ∀j,paperGapAllowed (gapChoiceFrom false d U j) (g j):=by
  intro j
  rw [gapChoiceFrom_false]
  unfold paperGapAllowed gapChoice
  by_cases hj:0<j.val∧j.val<d
  · rw [dif_pos hj]
    intro hb
    have H:=h ⟨j.val-1,by omega⟩ ⟨j.val,hj.2⟩ (by simp;omega) (of_decide_eq_true hb)
    exact H
  · rw [dif_neg hj]
    simp

theorem gapChoiceFrom_exists (D:SmallRadialProjection k)(d:ℕ)(U:Fin d→Fin n×Bool)
    (g:Fin (d+1)→FreeRankTwo)(b:Bool)
    (h:∀j,paperGapAllowed (gapChoiceFrom b d U j) (g j)):
    ∃C:GapChoice n (List.ofFn U) b,
      C.pattern (k:=k)=patternOfGaps d U g ∧
      C.weight D=∏j:Fin (d+1),gapLawReal D (gapChoiceFrom b d U j) (g j):=by
  induction d generalizing b with
  | zero=>
    have h₀:=h 0
    rw [gapChoiceFrom_zero] at h₀
    rw [List.ofFn_zero]
    refine ⟨GapChoice.last (g 0) h₀,rfl,?_⟩
    simp [GapChoice.weight,gapChoiceFrom_zero]
  | succ d ih=>
    let V:=fun i:Fin d=>U i.succ
    let G:=fun j:Fin (d+1)=>g j.succ
    let c:=nextGapFlag (U 0) (List.ofFn V)
    have ht:∀j,paperGapAllowed (gapChoiceFrom c d V j) (G j):=by
      intro j
      exact gapChoiceFrom_succ b d U j ▸ h j.succ
    obtain ⟨C,hC,hW⟩:=ih V G c ht
    have h₀:=h 0
    rw [gapChoiceFrom_zero] at h₀
    rw [List.ofFn_succ]
    refine ⟨GapChoice.next (a:=U 0) (g 0) h₀ C,?_,?_⟩
    · change GapPattern.next (baseWord (g 0)) (U 0).1 (U 0).2 C.pattern=_
      rw [hC]
      rfl
    · rw [GapChoice.weight,hW]
      conv_rhs => rw [Fin.prod_univ_succ,gapChoiceFrom_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      change gapLawReal D (gapChoiceFrom c d V j) (g j.succ)=gapLawReal D (gapChoiceFrom b (d+1) U j.succ) (g j.succ)
      rw [gapChoiceFrom_succ]

theorem gapProduct_singleton (D:SmallRadialProjection k)(d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo):
    gapProduct D d U {g}=ENNReal.ofReal (∏j:Fin (d+1),gapLawReal D (gapChoice d U j) (g j)):=by
  unfold gapProduct
  rw [Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),gapLaw_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>gapLawReal_nonneg _ _ _)]

theorem actual_gapChoice_from_tuple (D:SmallRadialProjection k)(d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo)
    (h:skeletonValid d U g):
    ∃C:GapChoice n (List.ofFn U) false,
      C.pattern (k:=k)=patternOfGaps d U g ∧
      ENNReal.ofReal (C.weight D)=gapProduct D d U {g}:=by
  obtain ⟨C,hC,hW⟩:=gapChoiceFrom_exists D d U g false (gapChoiceFrom_allowed_of_valid d U g h)
  refine ⟨C,hC,?_⟩
  rw [hW,gapProduct_singleton]
  simp_rw [gapChoiceFrom_false]

end PaperGenerator
end R587
