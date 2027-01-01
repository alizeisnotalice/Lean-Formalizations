module
public import R604.ActualFactorRootContinuationCut

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def AdjacentRealRoots (T:Finset ℝ)(l r:ℝ):Prop:=
  l∈T∧r∈T∧l<r∧∀z∈Ioo l r,z∉T

def RootGapSample (T:Finset ℝ)(B y:ℝ):Prop:=
  y∈T∨y=B∨y= -B∨∃l r,AdjacentRealRoots T l r∧y=(l+r)/2

/-- Actual Boolean truth can be sampled on the roots, the midpoints
of genuine adjacent root gaps, and the two exterior representatives. -/
theorem actual_rootGapSample_reduction (a:SAExpr 1)(T:Finset ℝ)(B:ℝ)
    (hCut:a.realCut⊆T)(hBound:∀t∈T,|t|<B)(x:ℝ):
    ∃y,RootGapSample T B y∧(a.holds (scalarPoint x)↔a.holds (scalarPoint y)):=by
  classical
  by_cases hx:x∈T
  · exact ⟨x,Or.inl hx,Iff.rfl⟩
  let L:=T.filter (·<x)
  let R:=T.filter (x<·)
  by_cases hL:L.Nonempty
  · by_cases hR:R.Nonempty
    · let l:=L.max' hL
      let r:=R.min' hR
      have hl:=Finset.mem_filter.mp (Finset.max'_mem L hL)
      have hr:=Finset.mem_filter.mp (Finset.min'_mem R hR)
      have hNo:∀t∈Ioo l r,t∉T:=by
        intro t ht hT
        rcases lt_trichotomy t x with h|rfl|h
        · exact ht.1.not_ge (Finset.le_max' L t (Finset.mem_filter.mpr ⟨hT,h⟩))
        · exact hx hT
        · exact ht.2.not_ge (Finset.min'_le R t (Finset.mem_filter.mpr ⟨hT,h⟩))
      let z:ℝ:=(l+r)/2
      have hz:z∈Ioo l r:=⟨by dsimp [z];linarith [hl.2,hr.2],by dsimp [z];linarith [hl.2,hr.2]⟩
      refine ⟨z,Or.inr (Or.inr (Or.inr ⟨l,r,⟨hl.1,hr.1,hl.2.trans hr.2,hNo⟩,rfl⟩)),
        a.same_on_cut_free_unordered ?_⟩
      intro t ht hT
      have H:uIcc x z⊆Ioo l r:=by
        intro u hu
        exact ⟨(lt_min hl.2 hz.1).trans_le hu.1,hu.2.trans_lt (max_lt hr.2 hz.2)⟩
      exact hNo t (H ht) (hCut hT)
    · refine ⟨B,Or.inr (Or.inl rfl),a.same_on_cut_free_unordered ?_⟩
      have H:∀t∈T,t<x:=by
        intro t ht
        rcases lt_trichotomy t x with h|rfl|h
        · exact h
        · exact (hx ht).elim
        · exact (hR ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      intro t ht hT
      have hLtB:t<B:=(abs_lt.mp (hBound t (hCut hT))).2
      exact (lt_min (H t (hCut hT)) hLtB).not_ge ht.1
  · refine ⟨-B,Or.inr (Or.inr (Or.inl rfl)),a.same_on_cut_free_unordered ?_⟩
    have H:∀t∈T,x<t:=by
      intro t ht
      rcases lt_trichotomy t x with h|rfl|h
      · exact (hL ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      · exact (hx ht).elim
      · exact h
    intro t ht hT
    have hBlt:-B<t:=(abs_lt.mp (hBound t (hCut hT))).1
    exact (max_lt (H t (hCut hT)) hBlt).not_ge ht.2

theorem actual_rootGapSample_exists (a:SAExpr 1)(T:Finset ℝ)(B:ℝ)
    (hCut:a.realCut⊆T)(hBound:∀t∈T,|t|<B):
    (∃y:ℝ,a.holds (scalarPoint y))↔
      ∃y,RootGapSample T B y∧a.holds (scalarPoint y):=by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,h⟩:=actual_rootGapSample_reduction a T B hCut hBound x
    exact ⟨y,hy,h.mp hx⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

end
end R604
