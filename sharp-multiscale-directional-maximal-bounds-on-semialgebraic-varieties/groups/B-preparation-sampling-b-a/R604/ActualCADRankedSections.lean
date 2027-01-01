module
public import R604.ActualCADOrderedRootTransport
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

theorem realRootRank_lt_card {T:Finset ℝ}{r:ℝ}(hr:r∈T):
    realRootRank T r<T.card:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro H
  have HH:r∈T.filter (·<r):=H.symm▸hr
  exact (lt_irrefl r) (Finset.mem_filter.mp HH).2

theorem realRootRank_exists (T:Finset ℝ)(k:ℕ)(hk:k<T.card):
    ∃r∈T,realRootRank T r=k:=by
  have hSub:T.image (realRootRank T)⊆Finset.range T.card:=by
    intro j hj
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (realRootRank_lt_card hr)
  have hEq:T.image (realRootRank T)=Finset.range T.card:=by
    apply Finset.eq_of_subset_of_card_le hSub
    rw [Finset.card_range,Finset.card_image_of_injOn (realRootRank_injective_on T)]
  exact Finset.mem_image.mp (hEq.symm ▸ Finset.mem_range.mpr hk)

def cadRankedSection {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(k:ℕ)(x:Ambient n):ℝ:=
  rankedRootValue (cadRealRootUnion (D:=D) F x) k

theorem orderedRootTransport_card {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x y:Ambient n)(ε:ℝ)
    (hm:CADOrderedRootTransport (D:=D) F x y ε):
    (cadRealRootUnion (D:=D) F x).card=(cadRealRootUnion (D:=D) F y).card:=by
  obtain ⟨g,hd,ho,hc,hm⟩:=hm
  have H:(cadRealRootUnion (D:=D) F y)=
      (cadRealRootUnion (D:=D) F x).image g:=by
    ext r
    rw [hc]
    exact ⟨fun ⟨l,hl,h⟩=>Finset.mem_image.mpr ⟨l,hl,h.symm⟩,
      fun h=>by obtain ⟨l,hl,h⟩:=Finset.mem_image.mp h;exact ⟨l,hl,h.symm⟩⟩
  rw [H,Finset.card_image_of_injOn]
  intro l hl r hr he
  rcases lt_trichotomy l r with hlt|H|hgt
  · exact False.elim ((ne_of_lt (ho l hl r hr hlt)) he)
  · exact H
  · exact False.elim ((ne_of_lt (ho r hr l hl hgt)) he.symm)

theorem cadRootUnion_card_locallyConstant {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y):
    IsLocallyConstant fun x:C=>(cadRealRootUnion (D:=D) F x.val).card:=by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [actual_cad_ordered_root_transport_local F hF C hC x 1 zero_lt_one] with y hy
  exact (orderedRootTransport_card F x.val y.val 1 hy).symm

theorem cadRootUnion_card_constant {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hConn:IsPreconnected C)(x y:C):
    (cadRealRootUnion (D:=D) F x.val).card=(cadRealRootUnion (D:=D) F y.val).card:=by
  letI:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hConn
  exact (cadRootUnion_card_locallyConstant F hF C hC).apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ x) (Set.mem_univ y)

theorem cadRankedSection_continuous {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)(k:ℕ):
    Continuous fun x:C=>cadRankedSection (D:=D) F k x.val:=by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [actual_cad_ordered_root_transport_local F hF C hC x ε hε] with y hy
  have hCard:=orderedRootTransport_card F x.val y.val ε hy
  obtain ⟨g,hd,ho,hc,hm⟩:=hy
  let X:=cadRealRootUnion (D:=D) F x.val
  let Y:=cadRealRootUnion (D:=D) F y.val
  by_cases hk:k<X.card
  · obtain ⟨r,hr,hRank⟩:=realRootRank_exists X k hk
    have hY:g r∈Y:=(hc _).mpr ⟨r,hr,rfl⟩
    have hRankY:realRootRank Y (g r)=k:=(realRootRank_transport ho hc hr).trans hRank
    change dist (rankedRootValue Y k) (rankedRootValue X k)<ε
    rw [rankedRootValue_eq hr hRank,rankedRootValue_eq hY hRankY,dist_comm,Real.dist_eq]
    exact hd r hr
  · have Hx:¬∃r∈X,realRootRank X r=k:=by
      rintro ⟨r,hr,he⟩
      have H:=realRootRank_lt_card hr
      omega
    have Hy:¬∃r∈Y,realRootRank Y r=k:=by
      rintro ⟨r,hr,he⟩
      have H:=realRootRank_lt_card hr
      change X.card=Y.card at hCard
      omega
    change dist (rankedRootValue Y k) (rankedRootValue X k)<ε
    simp [rankedRootValue,Hx,Hy,hε]

theorem cadRankedSection_membership_locallyConstant {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (k:ℕ)(i:CADDerivativeIndex s D)
    (hk:∀x:C,k<(cadRealRootUnion (D:=D) F x.val).card):
    IsLocallyConstant fun x:C=>cadRankedSection (D:=D) F k x.val∈
      (cadSpecializedRealPolynomial F i x.val).roots.toFinset:=by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [actual_cad_ordered_root_transport_local F hF C hC x 1 zero_lt_one] with y hy
  obtain ⟨g,hd,ho,hc,hm⟩:=hy
  let X:=cadRealRootUnion (D:=D) F x.val
  let Y:=cadRealRootUnion (D:=D) F y.val
  obtain ⟨r,hr,hRank⟩:=realRootRank_exists X k (hk x)
  have hY:g r∈Y:=(hc _).mpr ⟨r,hr,rfl⟩
  have hRankY:realRootRank Y (g r)=k:=(realRootRank_transport ho hc hr).trans hRank
  change (rankedRootValue Y k∈_)=(rankedRootValue X k∈_)
  rw [rankedRootValue_eq hr hRank,rankedRootValue_eq hY hRankY]
  exact propext (hm i r hr).symm

end
end R604
