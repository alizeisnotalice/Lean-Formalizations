module
public import R587.PublicPaperVocabulary
public import R587.ActualIntegerSelector
public import R587.ActualOverheadAppend
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}
-- R587.PaperGenerator.PaperWord is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.GapPattern is defined in the literal public mathematical vocabulary.

def GapPattern.gaps : GapPattern n k→List (PaperWord n k)
  | .last g=>[g]
  | .next g _ _ p=>g::p.gaps

def GapPattern.d : GapPattern n k→ℕ
  | .last _=>0
  | .next _ _ _ p=>p.d+1

-- R587.PaperGenerator.GapPattern.blocks is defined in the literal public mathematical vocabulary.

-- R587.PaperGenerator.GapPattern.word is defined in the literal public mathematical vocabulary.

def IsBaseWord (g:PaperWord n k):Prop:=∀a∈g,a.1.category≤1

def GapPattern.validGaps (p:GapPattern n k):Prop:=
  ∀g∈p.gaps,IsBaseWord g ∧ cleanWord g

/-- The isolated gap length is exactly a word length in the same target
group and does not involve L. -/
def isolatedGapLength (g:PaperWord n k):ℕ:=
  FreeGroup.norm (prefixLift (prefixFamily n k) (fun _=>1) (FreeGroup.mk g))

theorem isolatedGapLength_eq (g:PaperWord n k)(hg:cleanWord g):
    isolatedGapLength g=g.length+codeOverhead (prefixFamily n k) g:=by
  rw [isolatedGapLength,prefixLift_norm _ _ (by simp),FreeGroup.toWord_mk,cleanWord_reduce _ hg]
  simp

theorem isolatedGapLength_same_embedding (L:ℕ)(hL:0<L)
    (g:PaperWord n k)(hg:cleanWord g)(hb:IsBaseWord g):
    FreeGroup.norm (prefixLift (prefixFamily n k) (paperExponents L) (FreeGroup.mk g))=
      isolatedGapLength g:=by
  rw [prefixLift_norm _ _ (paperExponents_pos hL),FreeGroup.toWord_mk,
    cleanWord_reduce _ hg,isolatedGapLength_eq g hg]
  have he:∀a∈g,paperExponents L a.1=1:=by
    intro a ha
    have H:=hb a ha
    rcases a with ⟨a,b⟩
    cases a <;> simp [category,paperExponents] at H ⊢
  have hh:g.map (fun a=>paperExponents L a.1)=g.map (fun _=>1):=
    by
      apply List.map_congr_left
      exact he
  rw [hh]
  simp

theorem paperCode_bound (a:PaperGenerator n k):
    a.code.length≤6+bitWidth n k:=by
  rw [code_length]
  have h:a.category≤4:=by cases a <;> simp [category]
  split <;> omega

theorem GapPattern.gaps_length (p:GapPattern n k):p.gaps.length=p.d+1:=by
  induction p with
  | last g=>rfl
  | next g i s p ih=>simp [gaps,d,ih]

theorem GapPattern.blocks_length (p:GapPattern n k):p.blocks.length=2*p.d+1:=by
  induction p with
  | last g=>rfl
  | next g i s p ih=>simp [blocks,d,ih];omega

theorem GapPattern.middle (p:GapPattern n k)(hp:p.validGaps):isMiddleWord p.word:=by
  induction p with
  | last g=>
    have h:=hp g (by simp [gaps])
    intro a ha
    exact (h.1 a (by simpa [word,blocks] using ha)).trans (by decide)
  | next g i s p ih=>
    intro a ha
    have hg:=hp g (by simp [gaps])
    have ht:p.validGaps:=fun g hg=>hp g (by simp [gaps,hg])
    -- use the definition directly so no cancellation or word quotient
    simp only [word,blocks,List.flatten_cons,List.mem_append,List.mem_singleton] at ha
    rcases ha with h|h|h
    · exact (hg.1 a h).trans (by decide)
    · subst a;simp [category]
    · exact ih ht a h

theorem baseCount_base (g:PaperWord n k)(hg:IsBaseWord g):baseCount g=g.length:=by
  unfold baseCount
  have he:g.filter (fun a=>a.1.category≤1)=g:=List.filter_eq_self.mpr (fun a ha=>by simpa using hg a ha)
  rw [he]

theorem uCount_base (g:PaperWord n k)(hg:IsBaseWord g):uCount g=0:=by
  unfold uCount
  have he:g.filter (fun a=>a.1.category=2)=[]:=List.filter_eq_nil_iff.mpr (fun a ha=>by
    have H:=hg a ha
    simp;omega)
  rw [he];rfl

theorem GapPattern.counts (p:GapPattern n k)(hp:p.validGaps):
    uCount p.word=p.d ∧ baseCount p.word=(p.gaps.map List.length).sum:=by
  induction p with
  | last g=>
    have h:=hp g (by simp [gaps])
    simpa [word,blocks,gaps,d] using And.intro (uCount_base g h.1) (baseCount_base g h.1)
  | next g i s p ih=>
    have hg:=hp g (by simp [gaps])
    have ht:p.validGaps:=fun g hg=>hp g (by simp [gaps,hg])
    obtain ⟨h₁,h₂⟩:=ih ht
    have he:(GapPattern.next g i s p).word=g++[(u i,s)]++p.word:=by simp [word,blocks,List.append_assoc]
    rw [he]
    have h₃:=uCount_base g hg.1
    have h₄:=baseCount_base g hg.1
    have hu : uCount (g++[(u i,s)]++p.word)=uCount g+1+uCount p.word:=by
      unfold uCount
      simp [List.filter_append,category,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    have hb : baseCount (g++[(u i,s)]++p.word)=baseCount g+baseCount p.word:=by
      unfold baseCount
      simp [List.filter_append,category,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    rw [hu,hb,h₁,h₂,h₃,h₄]
    simp [gaps,d,Nat.add_comm]

def GapPattern.gapOverheads (p:GapPattern n k):ℕ:=
  (p.gaps.map (codeOverhead (prefixFamily n k))).sum

theorem GapPattern.blockOverheads_bounds (p:GapPattern n k):
    p.gapOverheads≤(p.blocks.map (codeOverhead (prefixFamily n k))).sum ∧
    (p.blocks.map (codeOverhead (prefixFamily n k))).sum≤p.gapOverheads+2*(6+bitWidth n k)*p.d:=by
  induction p with
  | last g=>simp [gapOverheads,gaps,blocks,d]
  | next g i s p ih=>
    obtain ⟨h₁,h₂⟩:=ih
    have h₃ : ((prefixFamily n k).code (u i)).length≤6+bitWidth n k:=paperCode_bound (u (k:=k) i)
    simp only [blocks,List.map_cons,List.sum_cons,codeOverhead_singleton,gapOverheads,gaps,d,Nat.mul_succ] at h₁ h₂ ⊢
    change _ ≤ _ ∧ _ ≤ _
    omega

theorem GapPattern.gapLength_sum (p:GapPattern n k)(hp:p.validGaps):
    (p.gaps.map isolatedGapLength).sum=(p.gaps.map List.length).sum+p.gapOverheads:=by
  unfold gapOverheads
  induction p with
  | last g=>
    have h:=hp g (by simp [gaps])
    simp [gaps,isolatedGapLength_eq g h.2]
  | next g i s p ih=>
    have hg:=hp g (by simp [gaps])
    have ht:p.validGaps:=fun g hg=>hp g (by simp [gaps,hg])
    simp only [gaps,List.map_cons,List.sum_cons,isolatedGapLength_eq g hg.2]
    rw [ih ht]
    omega

/-- Equation (8.4) with an explicit constant, including zero d and
arbitrary identity gaps. The same H is used by the exact selector. -/
theorem gap_stitching_literal (p:GapPattern n k)(hk:0<k)
    (hp:p.validGaps):
    |(markedH hk p.word:ℤ)-((p.gaps.map isolatedGapLength).sum:ℤ)|
      ≤ (4*(6+bitWidth n k)*(p.d+2):ℕ):=by
  let K:=6+bitWidth n k
  let a:Fin k:=⟨0,hk⟩
  let B:List (PaperWord n k):=[(row a,true)]::p.blocks++[[(col a,true)]]
  have hB:B.flatten=markedWord a a p.word:=by simp [B,GapPattern.word,markedWord,List.append_assoc]
  have hlen:B.length=2*p.d+3:=by simp [B,p.blocks_length]
  obtain ⟨h₁,h₂⟩:=codeOverhead_flatten_bounds (prefixFamily n k) K paperCode_bound B
  rw [hB] at h₁ h₂
  rw [hlen] at h₂
  obtain ⟨h₃,h₄⟩:=p.blockOverheads_bounds
  have hrow : ((prefixFamily n k).code (row a)).length≤K:=paperCode_bound (row (n:=n) a)
  have hcol : ((prefixFamily n k).code (col a)).length≤K:=paperCode_bound (col (n:=n) a)
  simp only [B,List.map_cons,List.map_append,List.sum_cons,List.sum_append,List.map_nil,List.sum_nil,add_zero,codeOverhead_singleton] at h₁ h₂
  change _ ≤ _ at h₁ h₂
  have hb:= (p.counts hp).2
  have hsum:=p.gapLength_sum hp
  rw [hsum,←hb]
  unfold markedH
  rw [abs_le]
  constructor <;> push_cast <;> dsimp [K,a] at * <;> nlinarith

end PaperGenerator
end R587
