module
public import R533.ActualContactExactProjection
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Data.Set.Card

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K R U I:Type*}[Field F][DecidableEq F][Field K][Algebra F K][IsAlgClosed K]
  [CharZero F][CharZero K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

theorem contact_radical_monic (p:F[X]):(UniqueFactorizationMonoid.radical p).Monic:=by
  by_cases hp:p=0
  · simp[hp]
  unfold UniqueFactorizationMonoid.radical
  apply Polynomial.monic_prod_of_monic
  intro q hq
  rw[UniqueFactorizationMonoid.mem_primeFactors] at hq
  exact (Polynomial.mem_normalizedFactors_iff hp).1 hq |>.2.1

theorem contactExactEliminant_monic (E:ContactExpr F R (Option U)):
    (contactExactEliminant (I:=I) E).Monic:=contact_radical_monic _

/-- The algebraic degree is exactly the number of actual complexified
contact values. This reduces the remaining quantitative estimate to the
true algebraic counting problem, not a degree-equivalent assumption. -/
theorem contactExactEliminant_degree_eq_projected_count (E:ContactExpr F R (Option U)):
    (contactExactEliminant (I:=I) E).natDegree=
      {t:K|∃x:R→K,∃u:U→K,∃z w:I→K,ActualContactCritical (algebraMap F K) E x u z w t}.ncard:=by
  classical
  let p:=contactExactEliminant (I:=I) E
  have hp:p≠0:=contactExactEliminant_ne_zero E
  have hS:p.Separable:=PerfectField.separable_iff_squarefree.2 (contactExactEliminant_squarefree E)
  have he:p.rootSet K={t:K|∃x:R→K,∃u:U→K,∃z w:I→K,ActualContactCritical (algebraMap F K) E x u z w t}:=by
    ext t
    rw[Polynomial.mem_rootSet_of_ne hp]
    exact actual_contact_exact_projection E t
  rw[←he,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  exact (Polynomial.card_rootSet_eq_natDegree hS (IsAlgClosed.splits _)).symm

end
end R533.Actual
