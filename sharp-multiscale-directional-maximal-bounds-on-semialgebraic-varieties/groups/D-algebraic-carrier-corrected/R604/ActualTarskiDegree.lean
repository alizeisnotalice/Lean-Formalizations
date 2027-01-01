module
public import R604.ActualSturmRootEnumeration

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def queryDegreeBound (Q:ScalarSignQueries)(d:ℕ):Prop:=
  ∀q∈Q,q.2.natDegree≤d

theorem constQuery_degree (k:ℤ)(d:ℕ):queryDegreeBound (constQuery k) d:=by
  simp [queryDegreeBound,constQuery]

theorem queryDegree_append {A B:ScalarSignQueries}{d:ℕ}
    (hA:queryDegreeBound A d)(hB:queryDegreeBound B d):queryDegreeBound (A++B) d:=by
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact hA q h
  · exact hB q h

theorem queryDegree_mono {Q:ScalarSignQueries}{d e:ℕ}
    (h:queryDegreeBound Q d)(hde:d≤e):queryDegreeBound Q e:=
  fun q hq=>(h q hq).trans hde

theorem scaleQueries_degree (k:ℤ){Q:ScalarSignQueries}{d:ℕ}
    (h:queryDegreeBound Q d):queryDegreeBound (scaleQueries k Q) d:=by
  intro q hq
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hq
  exact h r hr

theorem mulQueries_degree {A B:ScalarSignQueries}{d e:ℕ}
    (hA:queryDegreeBound A d)(hB:queryDegreeBound B e):
    queryDegreeBound (mulQueries A B) (d+e):=by
  induction A with
  | nil=>simp [queryDegreeBound,mulQueries]
  | cons q qs ih=>
    rw [mulQueries]
    apply queryDegree_append
    · intro r hr
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hr
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hA q (by simp)) (hB b hb))
    · apply ih
      intro r hr
      exact hA r (by simp [hr])

/-- Degree of every polynomial appearing in the exact sign expansion
is polynomially controlled. This does not claim a polynomial bound
on the number of query terms. -/
theorem finiteSignQueries_degree (a:SAExpr 1):
    queryDegreeBound a.finiteSignQueries (2*a.size*a.degree):=by
  induction a with
  | truth=>exact constQuery_degree _ _
  | falsity=>simp [SAExpr.finiteSignQueries,queryDegreeBound]
  | eqZero p=>
    intro q hq
    simp only [SAExpr.finiteSignQueries,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl
    · simp
    · have h:=mvToUnivariate_degree p
      simp only [SAExpr.size,SAExpr.degree]
      exact Polynomial.natDegree_mul_le.trans (by omega)
  | gtZero p=>
    intro q hq
    simp only [SAExpr.finiteSignQueries,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl
    · have h:=mvToUnivariate_degree p
      simp only [SAExpr.size,SAExpr.degree]
      omega
    · have h:=mvToUnivariate_degree p
      simp only [SAExpr.size,SAExpr.degree]
      exact Polynomial.natDegree_mul_le.trans (by omega)
  | neg a ia=>
    rw [SAExpr.finiteSignQueries]
    refine queryDegree_append (constQuery_degree _ _) (queryDegree_mono (scaleQueries_degree _ ia) ?_)
    simp only [SAExpr.size,SAExpr.degree]
    nlinarith
  | conj a b ia ib=>
    rw [SAExpr.finiteSignQueries]
    refine queryDegree_mono (mulQueries_degree ia ib) ?_
    simp only [SAExpr.size,SAExpr.degree]
    have hA:=Nat.mul_le_mul_left (2*a.size) (le_max_left a.degree b.degree)
    have hB:=Nat.mul_le_mul_left (2*b.size) (le_max_right a.degree b.degree)
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  | disj a b ia ib=>
    have hA:=Nat.mul_le_mul_left (2*a.size) (le_max_left a.degree b.degree)
    have hB:=Nat.mul_le_mul_left (2*b.size) (le_max_right a.degree b.degree)
    have ht:2*a.size*a.degree+2*b.size*b.degree≤2*(a.disj b).size*(a.disj b).degree:=by
      simp only [SAExpr.size,SAExpr.degree]
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    rw [SAExpr.finiteSignQueries]
    apply queryDegree_append
    · apply queryDegree_append
      · exact queryDegree_mono (scaleQueries_degree _ ia) (by omega)
      · exact queryDegree_mono (scaleQueries_degree _ ib) (by omega)
    · exact queryDegree_mono (scaleQueries_degree _ (mulQueries_degree ia ib)) ht

end
end R604
