module
public import R604.ActualSemialgebraicScalarBranchCount

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def realRootRank (T:Finset ℝ)(r:ℝ):ℕ:=(T.filter (·<r)).card

theorem realRootRank_injective_on (T:Finset ℝ):
    Set.InjOn (realRootRank T) (↑T:Set ℝ):=by
  intro l hl r hr h
  have H:cutRank T l=cutRank T r:=Fin.ext h
  rcases lt_trichotomy l r with hlt|hEq|hgt
  · exact (cutRank_equal_no_root hlt.le H l ⟨le_rfl,hlt⟩ hl).elim
  · exact hEq
  · exact (cutRank_equal_no_root hgt.le H.symm r ⟨le_rfl,hgt⟩ hr).elim

theorem realRootRank_transport {T U:Finset ℝ}{g:ℝ→ℝ}
    (hO:∀l∈T,∀r∈T,l<r→g l<g r)
    (hC:∀y:ℝ,y∈U↔∃r∈T,y=g r) {r:ℝ}(hr:r∈T):
    realRootRank U (g r)=realRootRank T r:=by
  classical
  have hEq:(T.filter (·<r)).image g=U.filter (·<g r):=by
    ext y
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨l,⟨hl,hlt⟩,rfl⟩
      exact ⟨(hC _).mpr ⟨l,hl,rfl⟩,hO l hl r hr hlt⟩
    · rintro ⟨hy,hlt⟩
      obtain ⟨l,hl,rfl⟩:=(hC y).mp hy
      exact ⟨l,⟨hl,(rootBranch_orderReflect hO hl hr).mp hlt⟩,rfl⟩
  unfold realRootRank
  rw [←hEq]
  apply Finset.card_image_iff.mpr
  intro l hl v hv H
  have hl':l∈T:=(Finset.mem_filter.mp hl).1
  have hv':v∈T:=(Finset.mem_filter.mp hv).1
  rcases lt_trichotomy l v with hlt|hEq|hgt
  · exact (ne_of_lt (hO l hl' v hv' hlt) H).elim
  · exact hEq
  · exact (ne_of_gt (hO v hv' l hl' hgt) H).elim

def rankedRootValue (R:Finset ℝ)(k:ℕ):ℝ:=
  if h:∃r∈R,realRootRank R r=k then Classical.choose h else 0

theorem rankedRootValue_spec (R:Finset ℝ)(k:ℕ)
    (h:∃r∈R,realRootRank R r=k):
    rankedRootValue R k∈R∧realRootRank R (rankedRootValue R k)=k:=by
  unfold rankedRootValue
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem rankedRootValue_eq {R:Finset ℝ}{k:ℕ}{r:ℝ}
    (hr:r∈R)(h:realRootRank R r=k):
    rankedRootValue R k=r:=by
  have H:=rankedRootValue_spec R k ⟨r,hr,h⟩
  exact realRootRank_injective_on R H.1 hr (H.2.trans h.symm)

end
end R604
