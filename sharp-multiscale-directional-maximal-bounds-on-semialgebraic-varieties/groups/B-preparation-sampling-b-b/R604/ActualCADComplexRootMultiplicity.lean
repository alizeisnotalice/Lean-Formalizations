module
public import R604.ActualCADProjectionRankConstancy
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Multiset.UnionInter

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section

theorem euclidean_gcd_nonzero_left {K:Type*}[Field K](p q:K[X])(hp:p≠0):
    EuclideanDomain.gcd p q≠0:=by
  intro h
  have H:=EuclideanDomain.gcd_dvd_left p q
  rw [h,zero_dvd_iff] at H
  exact hp H

theorem euclidean_gcd_degree_map {K L:Type*}[Field K][Field L]
    (f:K→+*L)(p q:K[X])(hp:p≠0):
    (EuclideanDomain.gcd (p.map f) (q.map f)).natDegree=
      (EuclideanDomain.gcd p q).natDegree:=by
  let g:=EuclideanDomain.gcd p q
  let G:=EuclideanDomain.gcd (p.map f) (q.map f)
  have hg:g≠0:=euclidean_gcd_nonzero_left p q hp
  have hg':g.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr hg
  have hG:G≠0:=euclidean_gcd_nonzero_left _ _
    ((Polynomial.map_ne_zero_iff f.injective).mpr hp)
  have h1:g.map f∣G:=EuclideanDomain.dvd_gcd
    (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_left p q))
    (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_right p q))
  have h2:G∣g.map f:=by
    have H:=congrArg (fun w:K[X]=>w.map f) (EuclideanDomain.gcd_eq_gcd_ab p q)
    change (g.map f)=_ at H
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at H
    rw [H]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  change G.natDegree=g.natDegree
  rw [←Polynomial.natDegree_map_eq_of_injective f.injective g]
  exact le_antisymm (Polynomial.natDegree_le_of_dvd h2 hg')
    (Polynomial.natDegree_le_of_dvd h1 hG)

theorem euclidean_gcd_rootMultiplicity {K:Type*}[Field K](p q:K[X])
    (hp:p≠0)(hq:q≠0)(z:K):
    (EuclideanDomain.gcd p q).rootMultiplicity z =
      min (p.rootMultiplicity z) (q.rootMultiplicity z):=by
  apply le_antisymm
  · exact le_min
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left p q) z)
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right p q) z)
  · rw [Polynomial.le_rootMultiplicity_iff (euclidean_gcd_nonzero_left p q hp)]
    apply EuclideanDomain.dvd_gcd
    · rw [←Polynomial.le_rootMultiplicity_iff hp];exact min_le_left _ _
    · rw [←Polynomial.le_rootMultiplicity_iff hq];exact min_le_right _ _

theorem euclidean_gcd_roots_inter {K:Type*}[Field K](p q:K[X])
    (hp:p≠0)(hq:q≠0):
    (EuclideanDomain.gcd p q).roots=p.roots∩q.roots:=by
  ext z
  simp only [Multiset.count_inter,Polynomial.count_roots,euclidean_gcd_rootMultiplicity p q hp hq]

theorem euclidean_gcd_complex_roots_card (p q:ℂ[X]) (hp:p≠0)(hq:q≠0):
    (p.roots∩q.roots).card=(EuclideanDomain.gcd p q).natDegree:=by
  rw [←euclidean_gcd_roots_inter p q hp hq]
  exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm

theorem euclidean_gcd_derivative_roots_sub_dedup (p:ℂ[X])(hp:0<p.natDegree):
    (EuclideanDomain.gcd p p.derivative).roots=p.roots-p.roots.dedup:=by
  have hp0:p≠0:=fun h=>by simp [h] at hp
  have hd:p.derivative≠0:=Polynomial.derivative_ne_zero.mpr hp.ne'
  ext z
  simp only [Multiset.count_sub,Multiset.count_dedup,Polynomial.count_roots,
    euclidean_gcd_rootMultiplicity p p.derivative hp0 hd]
  split_ifs with hz
  · have H: p.IsRoot z:=(Polynomial.mem_roots hp0).mp hz
    rw [Polynomial.derivative_rootMultiplicity_of_root H]
    omega
  · have H:p.rootMultiplicity z=0:=by
      rw [←Polynomial.count_roots,Multiset.count_eq_zero]
      exact hz
    simp [H]

theorem complex_distinct_root_card (p:ℂ[X])(hp:0<p.natDegree):
    p.roots.toFinset.card=p.natDegree-(EuclideanDomain.gcd p p.derivative).natDegree:=by
  have H:=euclidean_gcd_derivative_roots_sub_dedup p hp
  have hS: (EuclideanDomain.gcd p p.derivative).natDegree=
      (EuclideanDomain.gcd p p.derivative).roots.card:=(IsAlgClosed.splits _).natDegree_eq_card_roots
  rw [H,Multiset.card_sub (Multiset.dedup_le _)] at hS
  rw [hS,(IsAlgClosed.splits p).natDegree_eq_card_roots,Multiset.card_toFinset]
  have hD:=Multiset.card_le_card (Multiset.dedup_le p.roots)
  omega

end
end R604
