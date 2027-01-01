module
public import R604.ActualTarskiBooleanExpansion

@[expose] public section
namespace R604
open Set Polynomial SignType
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def queryRootCount (p:Polynomial ℝ)(Q:ScalarSignQueries):ℤ:=
  (Q.map (fun q=>q.1 * tarskiQueryOn p q.2 univ)).sum

theorem queryRootCount_eq (p:Polynomial ℝ)(Q:ScalarSignQueries):
    queryRootCount p Q=∑t∈p.roots.toFinset,ScalarSignQueries.eval Q t:=by
  classical
  induction Q with
  | nil=>simp [queryRootCount,ScalarSignQueries.eval]
  | cons q qs ih=>
    simp only [queryRootCount,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [ScalarSignQueries.eval,List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    congr 1
    simp [polynomialSignValue,Finset.mul_sum]

theorem queryRootCount_boolean (p:Polynomial ℝ)(a:SAExpr 1):
    queryRootCount p a.finiteSignQueries=
      a.queryWeight * ((p.roots.toFinset.filter (fun t=>a.holds (scalarPoint t))).card:ℤ):=by
  classical
  rw [queryRootCount_eq]
  simp_rw [actual_semialgebraic_boolean_sign_expansion]
  rw [←Finset.sum_filter]
  simp [mul_comm]

theorem queryRootCount_pos_iff (p:Polynomial ℝ)(a:SAExpr 1):
    0<queryRootCount p a.finiteSignQueries↔
      ∃t∈p.roots.toFinset,a.holds (scalarPoint t):=by
  classical
  rw [queryRootCount_boolean]
  have h:=a.queryWeight_pos
  rw [mul_pos_iff_of_pos_left h]
  rw [Int.natCast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

def sturmBooleanCount (p:Polynomial ℝ)(Q:ScalarSignQueries):ℤ:=
  (Q.map (fun q=>q.1 *
    (sturmSignVariations p (p.derivative*q.2)
      (fun s=>sign ((-1)^s.natDegree*s.leadingCoeff)) -
      sturmSignVariations p (p.derivative*q.2) (sign ∘ Polynomial.leadingCoeff)))).sum

theorem sturmBooleanCount_eq (p:Polynomial ℝ)(Q:ScalarSignQueries):
    sturmBooleanCount p Q=queryRootCount p Q:=by
  unfold sturmBooleanCount queryRootCount
  simp_rw [tarskiQueryOn_univ_eq_sturmSignVariations_sub]

theorem actual_sturm_boolean_root_existence (p:Polynomial ℝ)(a:SAExpr 1):
    (∃t∈p.roots.toFinset,a.holds (scalarPoint t))↔0<sturmBooleanCount p a.finiteSignQueries:=by
  rw [sturmBooleanCount_eq,queryRootCount_pos_iff]

end
end R604
