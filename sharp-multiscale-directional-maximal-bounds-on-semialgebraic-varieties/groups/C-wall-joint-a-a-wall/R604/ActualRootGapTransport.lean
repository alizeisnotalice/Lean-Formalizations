module
public import R604.ActualBivariateFiberCut

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem rootBranch_orderReflect {T:Finset ℝ}{g:ℝ→ℝ}
    (h:∀l∈T,∀r∈T,l<r→g l<g r)
    {l r:ℝ}(hl:l∈T)(hr:r∈T):
    g l<g r↔l<r:=by
  refine ⟨?_, h l hl r hr⟩
  intro H
  rcases lt_trichotomy l r with hlt|rfl|hgt
  · exact hlt
  · exact (lt_irrefl _ H).elim
  · exact ((h r hr l hl hgt).not_gt H).elim

theorem actual_adjacentRoot_transport {T U:Finset ℝ}{g:ℝ→ℝ}
    (h:∀l∈T,∀r∈T,l<r→g l<g r)
    (hU:∀y:ℝ,y∈U↔∃r∈T,y=g r)
    {l r:ℝ}(hl:l∈T)(hr:r∈T):
    AdjacentRealRoots U (g l) (g r)↔AdjacentRealRoots T l r:=by
  constructor
  · intro H
    refine ⟨hl,hr,(rootBranch_orderReflect h hl hr).mp H.2.2.1,?_⟩
    intro z hz hzt
    exact H.2.2.2 (g z) ⟨h l hl z hzt hz.1,h z hzt r hr hz.2⟩
      ((hU _).mpr ⟨z,hzt,rfl⟩)
  · intro H
    refine ⟨(hU _).mpr ⟨l,hl,rfl⟩,(hU _).mpr ⟨r,hr,rfl⟩,h l hl r hr H.2.2.1,?_⟩
    intro z hz hzu
    obtain ⟨w,hwt,rfl⟩:=(hU z).mp hzu
    exact H.2.2.2 w ⟨(rootBranch_orderReflect h hl hwt).mp hz.1,
        (rootBranch_orderReflect h hwt hr).mp hz.2⟩ hwt

theorem actual_local_rootBranch_order {T:Finset ℝ}{G:ℝ→ℝ→ℝ}{t:ℝ}
    (h:∀r∈T,G r t=r∧ContinuousAt (G r) t):
    ∀ᶠ u in 𝓝 t,∀l∈T,∀r∈T,l<r→G l u<G r u:=by
  apply (eventually_all_finset _).mpr
  intro l hl
  apply (eventually_all_finset _).mpr
  intro r hr
  by_cases H:l<r
  · have H0:G l t<G r t:=by rw [(h l hl).1,(h r hr).1];exact H
    exact ((h l hl).2.eventually_lt (h r hr).2 H0).mono (fun u hu _=>hu)
  · exact Filter.Eventually.of_forall (fun _ h=>False.elim (H h))

end
end R604
