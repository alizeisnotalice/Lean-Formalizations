module
public import R604.ActualSplitDegreeBounds

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

def allAtomRootRoster {n:ℕ}(a:SAExpr (n+1)):List (SAExpr (n+1)):=
  a.atoms.toList.flatMap (fun p=>parameterRootRoster (splitLastPolynomial p))

theorem allAtomRootRoster_length {n:ℕ}(a:SAExpr (n+1)):
    (allAtomRootRoster a).length≤a.size*a.degree:=by
  have H:∀L:List (MvPolynomial (Fin (n+1)) ℝ),(∀p∈L,p.totalDegree≤a.degree)→
      (L.flatMap (fun p=>parameterRootRoster (splitLastPolynomial p))).length≤L.length*a.degree:=by
    intro L
    induction L with
    | nil=>simp
    | cons p ps ih=>
      intro h
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      have hp:=(actual_original_root_roster_length p).trans (h p (by simp))
      have hs:=ih fun q hq=>h q (by simp [hq])
      omega
  have h:=H a.atoms.toList fun p hp=>a.atoms_degree p (Finset.mem_toList.mp hp)
  exact h.trans (by rw [Finset.length_toList];exact Nat.mul_le_mul_right _ a.atoms_card)

theorem allAtomRootRoster_graph {n:ℕ}(a:SAExpr (n+1))(b:SAExpr (n+1))(hb:b∈allAtomRootRoster a):
    lastCoordinateGraph b.denotation:=by
  obtain ⟨p,hp,hb⟩:=List.mem_flatMap.mp hb
  exact parameterRootRoster_graph _ b hb

/-- All genuine nonidentically-zero Boolean atom cut roots, for
every parameter fiber, are captured by an explicitly enumerated
polynomial number of joint semialgebraic last-coordinate graphs.
This avoids any exponential enumeration of zero-specialization
subsets for the root roster itself. Description complexity of the
individual joint graphs remains to be quantitatively bounded. -/
theorem actual_all_atom_root_roster {n:ℕ}(a:SAExpr (n+1))(y:Ambient n)(t:ℝ):
    t∈(trueFiberExpr a y).realCut↔∃b∈allAtomRootRoster a,b.holds (concatAmbient y (scalarPoint t)):=by
  classical
  let A:=trueFiberExpr a y
  constructor
  · intro ht
    have ht0:(mvToUnivariate A.cutPolynomial).eval t=0:=
      (Polynomial.mem_roots (mvToUnivariate_ne_zero A.cutPolynomial_ne_zero)).mp (Multiset.mem_toFinset.mp ht)
    rw [mvToUnivariate_eval] at ht0
    unfold SAExpr.cutPolynomial saEval at ht0
    rw [map_prod] at ht0
    obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp ht0
    obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
    change r∈(a.subst (scalarFiberPolynomials (m:=1) y)).atoms at hrA
    rw [SAExpr.atoms_subst_actual] at hrA
    obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
    have hP:=splitLastPolynomial_specialization p y
    have hpNZ:parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
      rw [hP];exact mvToUnivariate_ne_zero hrNZ
    have hpr:t∈(parameterPolynomialSpecialize (splitLastPolynomial p) y).roots.toFinset:=by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hpNZ).mpr
      rw [Polynomial.IsRoot,hP,mvToUnivariate_eval]
      exact hrz
    obtain ⟨b,hb,hbx⟩:=(actual_uniform_ordered_root_roster (splitLastPolynomial p) y t).mp hpr
    exact ⟨b,List.mem_flatMap.mpr ⟨p,Finset.mem_toList.mpr hpa,hb⟩,hbx⟩
  · rintro ⟨b,hb,hbx⟩
    obtain ⟨p,hp,hbr⟩:=List.mem_flatMap.mp hb
    have hpr:=(actual_uniform_ordered_root_roster (splitLastPolynomial p) y t).mpr ⟨b,hbr,hbx⟩
    let q:=saPolynomialSubst (scalarFiberPolynomials (m:=1) y) p
    have hpEq:parameterPolynomialSpecialize (splitLastPolynomial p) y=mvToUnivariate q:=
      splitLastPolynomial_specialization p y
    rw [hpEq] at hpr
    have hqNZ:q≠0:=by intro hz;rw [hz] at hpr;simpa [mvToUnivariate] using hpr
    have hqa:q∈A.atoms:=by
      change q∈(a.subst (scalarFiberPolynomials (m:=1) y)).atoms
      rw [SAExpr.atoms_subst_actual]
      exact Finset.mem_image.mpr ⟨p,Finset.mem_toList.mp hp,rfl⟩
    have hrt:saEval q (scalarPoint t)=0:=by
      rw [←mvToUnivariate_eval]
      exact (Polynomial.mem_roots (mvToUnivariate_ne_zero hqNZ)).mp (Multiset.mem_toFinset.mp hpr)
    by_contra hn
    exact A.realCut_nonzero hn q hqa hqNZ hrt

end
end R604
