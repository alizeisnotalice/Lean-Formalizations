module
public import R604.ActualJointOrderedRootGraph

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

def parameterRootRoster {n:ℕ}(p:ParameterPolynomial n):List (SAExpr (n+1)):=
  (List.range p.natDegree).map (jointOrderedRootExpr p)

theorem parameterRootRoster_length {n:ℕ}(p:ParameterPolynomial n):
    (parameterRootRoster p).length=p.natDegree:=by simp [parameterRootRoster]

theorem parameterRootRoster_graph {n:ℕ}(p:ParameterPolynomial n)(a:SAExpr (n+1))
    (ha:a∈parameterRootRoster p):
    lastCoordinateGraph a.denotation:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ha
  exact actual_joint_ordered_root_graph p k

theorem actualRootRank_lt_full_card {p:Polynomial ℝ}{t:ℝ}(ht:t∈p.roots.toFinset):
    lowerRootRank p t < p.roots.toFinset.card:=by
  have H:0<sturmBooleanCount p (rootRankQueries t)+1:=by
    rw [sturmRootRank_exact];positivity
  have hx:∃s∈p.roots.toFinset,sturmBooleanCount p (rootRankQueries s)=2*(lowerRootRank p t:ℤ):=
    ⟨t,ht,sturmRootRank_exact p t⟩
  exact (actualSturmRootIndex_iff _ _).mp hx

/-- The number of joint ordered-root graphs is bounded by the
formal input degree, uniformly in all parameters. Each graph is
genuinely quantifier-free semialgebraic. This statement controls the
number of graphs, not the complexity of each exhaustive description. -/
theorem actual_uniform_ordered_root_roster {n:ℕ}(p:ParameterPolynomial n)(y:Ambient n)(t:ℝ):
    t∈(parameterPolynomialSpecialize p y).roots.toFinset↔
      ∃a∈parameterRootRoster p,a.holds (concatAmbient y (scalarPoint t)):=by
  constructor
  · intro ht
    let P:=parameterPolynomialSpecialize p y
    let k:=lowerRootRank P t
    have hk:k<P.roots.toFinset.card:=actualRootRank_lt_full_card ht
    have hCard:P.roots.toFinset.card≤p.natDegree:=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
        (Polynomial.natDegree_map_le (f:=MvPolynomial.eval (fun i=>y i)) (p:=p)))
    exact ⟨jointOrderedRootExpr p k,List.mem_map.mpr
      ⟨k,List.mem_range.mpr (hk.trans_le hCard),rfl⟩,
      (actual_joint_ordered_root_expr p k y t).mpr ⟨ht,rfl⟩⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ha
    exact (actual_joint_ordered_root_expr p k y t).mp h |>.1

theorem actual_ordered_root_domain {n:ℕ}(p:ParameterPolynomial n)(k:ℕ)(y:Ambient n):
    (eliminateLastExistential (jointOrderedRootExpr p k)).holds y↔
      k<(parameterPolynomialSpecialize p y).roots.toFinset.card:=by
  rw [actual_eliminate_last_existential]
  simp_rw [actual_joint_ordered_root_expr]
  constructor
  · rintro ⟨t,ht,hk⟩
    rw [←hk]
    exact actualRootRank_lt_full_card ht
  · intro hk
    let i:Fin (parameterPolynomialSpecialize p y).roots.toFinset.card:=⟨k,hk⟩
    exact ⟨actualRootByRank _ i,actualRootByRank_mem _ _,actualRootByRank_rank _ _⟩

end
end R604
