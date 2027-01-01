module
public import R587.ActualGapChoiceMass
public import R587.ActualPaperFiniteCornerLaw
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder
variable {n k:ℕ}

theorem paperGapElement_true (D:SmallRadialProjection k):
    paperGapElement n D true=(paperProjection n D).val-(1/(k:ℝ))•1:=by
  change paperBaseEmbed n k ⟨D.centered,D.centered_mem⟩=
    paperBaseEmbed n k ⟨D.Q,D.mem⟩-(1/(k:ℝ))•1
  let Q:GroupVNType FreeRankTwo:=⟨D.Q,D.mem⟩
  have he: (⟨D.centered,D.centered_mem⟩:GroupVNType FreeRankTwo)=Q-(1/(k:ℝ))•1:=rfl
  have hmap (c:ℝ)(x:GroupVNType FreeRankTwo):paperBaseEmbed n k (c•x)=c•paperBaseEmbed n k x:=
    (paperBaseEmbed n k).toLinearMap.map_smul_of_tower c x
  rw [he,map_sub,hmap,map_one]

theorem paperGapElement_false (D:SmallRadialProjection k):
    paperGapElement n D false=(paperProjection n D).val:=rfl

/-- FreeGroup's true sign means a positive generator; the Chebyshev
word recurrence uses false for that orientation. Explicitly flip it. -/
def paperCornerToken (a:Fin n×Bool):CornerToken:=(a.1.val,!a.2)

theorem paperCornerToken_unitary (D:SmallRadialProjection k)(a:Fin n×Bool):
    ((groupLeftUnitary (paperTokenGroup (k:=k) a):unitary (PaperVN n k)):PaperVN n k)=
      cornerLetterValue ((paperProjection n D).val-(1/(k:ℝ))•1) (paperFiniteU n k) (cornerTokenLetter (paperCornerToken a)):=by
  rcases a with ⟨i,b⟩
  cases b
  · change (groupLeftUnitary ((FreeGroup.of (u i))⁻¹):unitary (PaperVN n k)).val=
      ((paperFiniteU n k i.val)⁻¹:unitary (PaperVN n k)).val
    rw [paperFiniteU,dif_pos i.isLt]
    exact congrArg Subtype.val ((groupLeftUnitaryHom (Γ:=PaperGroup n k)).map_inv (FreeGroup.of (u i)))
  · change (groupLeftUnitary (FreeGroup.of (u i)):unitary (PaperVN n k)).val=
      (paperFiniteU n k i.val).val
    rw [paperFiniteU,dif_pos i.isLt]
    rfl

theorem paperCornerToken_gap (D:SmallRadialProjection k)(a b:Fin n×Bool):
    paperGapElement n D (nextGapFlag a [b])=
      cornerTokenGap (paperProjection n D).val (1/(k:ℝ)) (paperCornerToken a) (paperCornerToken b):=by
  have he:(b=flipLetter a)↔(paperCornerToken a).1=(paperCornerToken b).1∧
    (paperCornerToken a).2≠(paperCornerToken b).2:=by
    rcases a with ⟨i,s⟩
    rcases b with ⟨j,t⟩
    cases s <;> cases t <;> simp [paperCornerToken,flipLetter,Fin.ext_iff,eq_comm]
  unfold nextGapFlag cornerTokenGap
  by_cases h:b=flipLetter a
  · simp only [decide_eq_true h,if_pos (he.mp h),paperGapElement_true]
  · simp only [decide_eq_false h,if_neg (fun H=>h (he.mpr H)),paperGapElement_false]

theorem paperCornerTokenTail_crosswalk (D:SmallRadialProjection k)(a:Fin n×Bool)(w:List (Fin n×Bool)):
    gapChoiceFactor D w (nextGapFlag a w)=
      cornerTokenTail (paperProjection n D).val (paperFiniteU n k) (1/(k:ℝ)) (paperCornerToken a) (w.map paperCornerToken)*
        (paperProjection n D).val:=by
  induction w generalizing a with
  | nil=>simp [gapChoiceFactor,nextGapFlag,paperGapElement_false,cornerTokenTail]
  | cons b w ih=>
    rw [gapChoiceFactor,paperCornerToken_unitary D b,ih b]
    rw [show nextGapFlag a (b::w)=nextGapFlag a [b] from rfl,paperCornerToken_gap]
    simp only [List.map_cons,cornerTokenTail,mul_assoc]

theorem paperCornerTokenWord_crosswalk (D:SmallRadialProjection k)(w:List (Fin n×Bool)):
    gapChoiceFactor D w false=cornerTokenWord (paperProjection n D).val (paperFiniteU n k) (1/(k:ℝ)) (w.map paperCornerToken):=by
  cases w with
  | nil=>rfl
  | cons a w=>
    rw [gapChoiceFactor,paperGapElement_false,paperCornerToken_unitary D a,paperCornerTokenTail_crosswalk]
    simp only [List.map_cons,cornerTokenWord,mul_assoc]

end PaperGenerator
end R587
