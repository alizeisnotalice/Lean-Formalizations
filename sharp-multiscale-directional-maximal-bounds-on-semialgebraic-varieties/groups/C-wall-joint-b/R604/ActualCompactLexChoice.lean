module
public import R604.ActualCADFreeChart

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section

/-- A fixed finite coordinate lexicographic minimum is attained
on every nonempty compact real set. The proof successively
restricts the compact set by equality at the previous minima. -/
def ambientLexLess {n:ℕ}(x y:Ambient n):Prop:=
  ∃j:Fin n,(∀i:Fin n,i<j→x i=y i)∧x j<y j

theorem actual_compact_lex_min {n:ℕ}{S:Set (Ambient n)}(hS:IsCompact S)(hne:S.Nonempty):
    ∃x∈S,∀y∈S,¬ambientLexLess y x:=by
  have H:∀k:ℕ,k≤n→∃x∈S,∀y∈S,∀j:Fin n,j.val<k→
      (∀i:Fin n,i<j→x i=y i)→x j≤y j:=by
    intro k
    induction k with
    | zero=>
      intro _
      obtain ⟨x,hx⟩:=hne
      exact ⟨x,hx,fun y hy j hj=>by omega⟩
    | succ k ih=>
      intro hk
      obtain ⟨x,hx,Hx⟩:=ih (by omega)
      let j:Fin n:=⟨k,by omega⟩
      let T: Set (Ambient n):=S∩{y|∀i:Fin n,i<j→x i=y i}
      have hT:T=S∩⋂i:Fin n,⋂(_ : i<j),{y|x i=y i}:=by
        ext y;simp [T]
      have hClosed:IsClosed (⋂i:Fin n,⋂(_ : i<j),{y:Ambient n|x i=y i}):=
        isClosed_iInter (fun i=>isClosed_iInter (fun _=>isClosed_eq continuous_const (continuous_apply i|>.comp (PiLp.continuous_ofLp 2 _))))
      have hTc:IsCompact T:=by rw [hT];exact hS.inter_right hClosed
      have hTne:T.Nonempty:=⟨x,hx,fun i _=>rfl⟩
      have hCont:Continuous (fun y:Ambient n=>y j):=(continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
      obtain ⟨z,hz,hZ⟩:=hTc.exists_isMinOn hTne hCont.continuousOn
      refine ⟨z,hz.1,fun y hy l hl hPre=>?_⟩
      rcases lt_or_eq_of_le (show l.val≤k by omega) with hL|hL
      · have hlj:l<j:=hL
        rw [←hz.2 l hlj]
        exact Hx y hy l hL (fun i hi=>(hz.2 i (hi.trans hlj)).trans (hPre i hi))
      · have he:l=j:=Fin.ext hL
        subst l
        exact hZ ⟨hy,fun i hi=>(hz.2 i hi).trans (hPre i hi)⟩
  obtain ⟨x,hx,Hx⟩:=H n le_rfl
  refine ⟨x,hx,?_⟩
  intro y hy h
  obtain ⟨j,hj,hLt⟩:=h
  exact (not_lt_of_ge (Hx y hy j j.isLt (fun i hi=>(hj i hi).symm))) hLt

theorem ambientLexLess_or_eq_or_reverse {n:ℕ}(x y:Ambient n):
    ambientLexLess x y∨x=y∨ambientLexLess y x:=by
  by_cases h:x=y
  · exact Or.inr (Or.inl h)
  have hDiff:∃j:Fin n,x j≠y j:=by
    by_contra! hn
    exact h (by ext j;exact hn j)
  let T:Finset (Fin n):=Finset.univ.filter (fun j=>x j≠y j)
  obtain ⟨j,hj⟩:=hDiff
  have hT:T.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k:=T.min' hT
  have hk:k∈T:=Finset.min'_mem _ _
  have hPre:∀i:Fin n,i<k→x i=y i:=by
    intro i hi
    by_contra! hI
    exact (not_le_of_gt hi) (Finset.min'_le T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hk).2 with hL|hR
  · exact Or.inl ⟨k,hPre,hL⟩
  · exact Or.inr (Or.inr ⟨k,fun i hi=>(hPre i hi).symm,hR⟩)

theorem actual_compact_lex_min_unique {n:ℕ}{S:Set (Ambient n)}{x y:Ambient n}
    (hx:x∈S)(hy:y∈S)(hX:∀z∈S,¬ambientLexLess z x)(hY:∀z∈S,¬ambientLexLess z y):x=y:=by
  rcases ambientLexLess_or_eq_or_reverse x y with h|h|h
  · exact (hY x hx h).elim
  · exact h
  · exact (hX y hy h).elim

end
end R604
