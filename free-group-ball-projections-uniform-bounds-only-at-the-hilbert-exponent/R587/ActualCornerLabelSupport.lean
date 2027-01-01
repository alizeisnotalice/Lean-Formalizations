module
public import R587.ActualCornerToeplitzCoefficients
public import R587.ActualPaperLabelMap
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set
open scoped CStarAlgebra ComplexOrder
variable {n k:ℕ}
set_option maxHeartbeats 1000000

def paperMiddleGroup (n k:ℕ):Subgroup (PaperGroup n k):=
  freeLetterFactor paperLabelIndex 0

theorem paperTokenGroup_middle (a:Fin n×Bool):
    paperTokenGroup (k:=k) a∈paperMiddleGroup n k:=by
  rcases a with ⟨i,b⟩
  cases b
  · change (FreeGroup.of (u i:PaperGenerator n k))⁻¹∈paperMiddleGroup n k
    exact (paperMiddleGroup n k).inv_mem (freeLetterFactor_of paperLabelIndex (.u i))
  · exact freeLetterFactor_of paperLabelIndex (.u i)

theorem GapChoice.groupWord_middle {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    C.groupWord (k:=k)∈paperMiddleGroup n k:=by
  induction C with
  | last g h=>rw [GapChoice.groupWord_last];exact paperBaseMap_mem_label g
  | next g h C ih =>
    rw [GapChoice.groupWord_next]
    exact (paperMiddleGroup n k).mul_mem ((paperMiddleGroup n k).mul_mem (paperBaseMap_mem_label g) (paperTokenGroup_middle _)) ih

theorem paperDegreeSupport_middle (m:Fin n→ℕ):
    paperDegreeSupport n k m⊆paperMiddleGroup n k:=by
  intro g hg
  obtain ⟨w,hwu⟩:=mem_iUnion.mp hg
  obtain ⟨hw,C,hC⟩:=mem_iUnion.mp hwu
  rw [←hC]
  exact C.groupWord_middle

theorem paperAmbientCoeff_off_middle (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ){g:PaperGroup n k}(hg:g∉paperMiddleGroup n k):
    paperAmbientCoeff D δ α β g=0:=by
  have h:=paperWaveProduct_support (n:=n) D hδ hδ1 α β 0
  have hg':g∉⋃m:Fin n→ℕ,paperDegreeSupport n k m:=by
    intro h'
    obtain ⟨m,hm⟩:=mem_iUnion.mp h'
    exact hg (paperDegreeSupport_middle m hm)
  exact h g hg'

theorem physicalCornerToeplitz_label_mem (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(c:ℕ)(S:Set ℝ)(hS:IsCompact S)(hs:S⊆Ico 0 (2*Real.pi))(i j:Fin k):
    ((physicalToeplitzMatrix S (paperWaveCenteredTime (n:=n) D δ α β c) i j:CornerType (paperProjection n D)):PaperVN n k)
      ∈paperLabelAlgebra n k 0:=by
  change groupColumnSupported _ _
  intro g hg
  rw [←groupVNCoeffCLM_apply,physicalCornerToeplitz_coeff D hδ hδ1 α β c S hS hs i j g,
    paperAmbientCoeff_off_middle D hδ hδ1 α β hg,zero_mul]

def labelledGroupWord (i j:Fin k)(g:PaperGroup n k):PaperGroup n k:=
  FreeGroup.of (.row i)*g*FreeGroup.of (.col j)

theorem paperMiddleGroup_middle_word {g:PaperGroup n k}(hg:g∈paperMiddleGroup n k):
    isMiddleWord g.toWord:=by
  intro a ha
  have h:=freeLetterFactor_word paperLabelIndex 0 hg a ha
  rcases a with ⟨x,b⟩
  cases x <;> simp [paperLabelIndex,category] at h ⊢

theorem labelledGroupWord_eq_marked (i j:Fin k)(g:PaperGroup n k):
    labelledGroupWord i j g=FreeGroup.mk (markedWord i j g.toWord):=by
  unfold labelledGroupWord markedWord
  rw [show (row i,true)::(g.toWord++[(col j,true)])=[(row i,true)]++(g.toWord++[(col j,true)]) from rfl,
    ←List.append_assoc,←FreeGroup.mul_mk,←FreeGroup.mul_mk,FreeGroup.mk_toWord]
  rfl

theorem labelledGroupWord_toWord (i j:Fin k){g:PaperGroup n k}(hg:g∈paperMiddleGroup n k):
    (labelledGroupWord i j g).toWord=markedWord i j g.toWord:=by
  rw [labelledGroupWord_eq_marked,FreeGroup.toWord_mk,cleanWord_reduce _ (markedWord_clean i j g.toWord (toWord_cleanWord g) (paperMiddleGroup_middle_word hg))]

theorem labelledGroupWord_unique {i j l m:Fin k}{g h:PaperGroup n k}
    (hg:g∈paperMiddleGroup n k)(hh:h∈paperMiddleGroup n k)
    (he:labelledGroupWord i j g=labelledGroupWord l m h):i=l ∧ j=m ∧ g=h:=by
  have H:=congrArg FreeGroup.toWord he
  rw [labelledGroupWord_toWord i j hg,labelledGroupWord_toWord l m hh] at H
  have hi:i=l:=by
    have E:=congrArg List.head? H
    simp [markedWord] at E
    exact E
  have hj:j=m:=by
    have E:=congrArg List.getLast? H
    unfold markedWord at E
    rw [←List.cons_append,←List.cons_append,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_append_of_ne_nil _ (by simp)] at E
    simpa using E
  subst l;subst m
  unfold labelledGroupWord at he
  exact ⟨rfl,rfl,mul_left_cancel (mul_right_cancel he)⟩

end PaperGenerator
end R587
