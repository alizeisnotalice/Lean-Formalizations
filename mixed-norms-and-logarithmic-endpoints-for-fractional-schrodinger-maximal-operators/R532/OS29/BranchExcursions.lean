module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace R532.OS29
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- True future-contact set of a continuous one-dimensional profile. -/
def futureContact (g:ℝ→ℝ):Set ℝ:=
  {x | x∈Icc (0:ℝ) 1 ∧ ∀y∈Icc x 1,g x≤g y}

theorem futureContact_closed {g:ℝ→ℝ}(hg:Continuous g):IsClosed (futureContact g):=by
  have he:futureContact g=Icc (0:ℝ) 1 ∩ ⋂y:Icc (0:ℝ) 1,Ici (y:ℝ) ∪ {x|g x≤g y}:=by
    ext x
    simp only [futureContact,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_union,mem_Ici]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro y
      by_cases hy:(y:ℝ)≤x
      · exact Or.inl hy
      · exact Or.inr (h y ⟨(lt_of_not_ge hy).le,y.prop.2⟩)
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro y hy
      rcases h ⟨y,⟨hx.1.trans hy.1,hy.2⟩⟩ with he|he
      · change y≤x at he; rw [le_antisymm he hy.1]
      · exact he
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun y=>isClosed_Ici.union (isClosed_le hg continuous_const))

theorem futureContact_zero {g:ℝ→ℝ}(hg0:g 0=0)(hg:∀x∈Icc (0:ℝ) 1,0≤g x):
    (0:ℝ)∈futureContact g:=⟨by norm_num,fun y hy=>hg0.symm ▸ hg y hy⟩

theorem futureContact_one (g:ℝ→ℝ):(1:ℝ)∈futureContact g:=by
  refine ⟨by norm_num,?_⟩
  intro y hy
  rw [le_antisymm hy.2 hy.1]

def excursionFamily (g:ℝ→ℝ):Set (ℝ×ℝ):=
  {p | p.1∈futureContact g ∧ p.2∈futureContact g ∧ p.1<p.2 ∧ Disjoint (Ioo p.1 p.2) (futureContact g)}

theorem excursion_interval_bounds {g:ℝ→ℝ}{p:ℝ×ℝ}(hp:p∈excursionFamily g):
    0≤p.1 ∧ p.1<p.2 ∧ p.2≤1:=⟨hp.1.1.1,hp.2.2.1,hp.2.1.1.2⟩

theorem excursion_covers_gap {g:ℝ→ℝ}(hg:Continuous g)(h0:(0:ℝ)∈futureContact g)
    {x:ℝ}(hx:x∈Icc (0:ℝ) 1)(hn:x∉futureContact g):
    ∃p∈excursionFamily g,x∈Ioo p.1 p.2:=by
  let S:=futureContact g
  have hS:IsClosed S:=futureContact_closed hg
  have hA:IsCompact (S∩Icc (0:ℝ) x):=isCompact_Icc.inter_left hS
  have hB:IsCompact (S∩Icc x 1):=isCompact_Icc.inter_left hS
  obtain ⟨a,ha,haMax⟩:=hA.exists_isGreatest ⟨0,h0,⟨le_rfl,hx.1⟩⟩
  obtain ⟨b,hb,hbMin⟩:=hB.exists_isLeast ⟨1,futureContact_one g,⟨hx.2,le_rfl⟩⟩
  have hax:a<x:=lt_of_le_of_ne ha.2.2 (fun h=>hn (h ▸ ha.1))
  have hxb:x<b:=lt_of_le_of_ne hb.2.1 (fun h=>hn (h.symm ▸ hb.1))
  refine ⟨(a,b),⟨ha.1,hb.1,hax.trans hxb,?_⟩,⟨hax,hxb⟩⟩
  rw [Set.disjoint_left]
  intro z hz hzS
  by_cases hzx:z≤x
  · exact not_lt_of_ge (haMax ⟨hzS,⟨ha.1.1.1.trans hz.1.le,hzx⟩⟩) hz.1
  · exact not_lt_of_ge (hbMin ⟨hzS,⟨(lt_of_not_ge hzx).le,hz.2.le.trans hb.1.1.2⟩⟩) hz.2

theorem excursion_family_pairwise {g:ℝ→ℝ}:
    (excursionFamily g).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro p hp q hq hpq
  change Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)
  rw [Set.disjoint_left]
  intro x hx hx'
  have hleft:p.1=q.1:=by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact False.elim (Set.disjoint_left.mp hp.2.2.2 ⟨h,hx'.1.trans hx.2⟩ hq.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp hq.2.2.2 ⟨h,hx.1.trans hx'.2⟩ hp.1)
  have hright:p.2=q.2:=by
    rcases lt_trichotomy p.2 q.2 with h|h|h
    · exact False.elim (Set.disjoint_left.mp hq.2.2.2 ⟨hx'.1.trans hx.2,h⟩ hp.2.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp hp.2.2.2 ⟨hx.1.trans hx'.2,h⟩ hq.2.1)
  exact hpq (Prod.ext hleft hright)

theorem excursion_family_countable {g:ℝ→ℝ}:(excursionFamily g).Countable:=
  excursion_family_pairwise.countable_of_nonempty_interior fun p hp=>by
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr hp.2.2.1

theorem excursion_superlinear {g:ℝ→ℝ}(hg:Continuous g){p:ℝ×ℝ}(hp:p∈excursionFamily g):
    g p.1=g p.2 ∧ ∀x∈Icc p.1 p.2,g p.1≤g x:=by
  have hLow:∀x∈Ioo p.1 p.2,g p.2≤g x:=by
    intro x hx
    have hx1:x≤1:=hx.2.le.trans hp.2.1.1.2
    obtain ⟨y,hy,hymin⟩:=
      isCompact_Icc.exists_isMinOn ⟨x,le_rfl,hx1⟩ hg.continuousOn
    have hyContact:y∈futureContact g:=by
      refine ⟨⟨hp.1.1.1.trans (hx.1.le.trans hy.1),hy.2⟩,?_⟩
      intro z hz; exact hymin ⟨hy.1.trans hz.1,hz.2⟩
    have hby:p.2≤y:=by
      by_contra! h
      exact Set.disjoint_left.mp hp.2.2.2 ⟨hx.1.trans_le hy.1,h⟩ hyContact
    exact (hp.2.1.2 y ⟨hby,hy.2⟩).trans (hymin ⟨le_rfl,hx1⟩)
  have hcl:closure (Ioo p.1 p.2)⊆{x|g p.2≤g x}:=
    closure_minimal hLow (isClosed_le continuous_const hg)
  have hEq:g p.1=g p.2:=by
    apply le_antisymm (hp.1.2 p.2 ⟨hp.2.2.1.le,hp.2.1.1.2⟩)
    apply hcl
    rw [closure_Ioo hp.2.2.1.ne]
    exact ⟨le_rfl,hp.2.2.1.le⟩
  refine ⟨hEq,?_⟩
  intro x hx
  exact hp.1.2 x ⟨hx.1,hx.2.trans hp.2.1.1.2⟩

end
end R532.OS29
