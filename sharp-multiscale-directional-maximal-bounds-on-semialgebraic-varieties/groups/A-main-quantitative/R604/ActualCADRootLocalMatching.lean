module
public import R604.ActualCADComplexRootCompactness

@[expose] public section
namespace R604
open Polynomial Filter Set
open scoped Classical Topology
noncomputable section

def ComplexRootMatching {d:ℕ}(p q:ℂ[X])(ε:ℝ):Prop :=
  ∃u v:Fin d→ℂ,ComplexRootRoster p u∧ComplexRootRoster q v∧
      ∀i,dist (u i) (v i)<ε

/-- Arbitrary first-countable parameter spaces, including lower-dimensional
cells, with fixed degree and continuous coefficients. -/
theorem complexRootMatching_local {X:Type*}[TopologicalSpace X][FrechetUrysohnSpace X]
    {d:ℕ}(P:X→ℂ[X])(x:X)(hp:∀y,P y≠0)(hd:∀y,(P y).natDegree=d)
    (hc:∀k,Continuous fun y=>(P y).coeff k)(ε:ℝ)(hε:0<ε):
    ∀ᶠy in 𝓝 x,ComplexRootMatching (d:=d) (P x) (P y) ε:=by
  by_contra H
  have hb: x∈closure {y:X | ¬ComplexRootMatching (d:=d) (P x) (P y) ε}:=
    mem_closure_iff_frequently.mpr (by simpa only [Set.mem_setOf_eq,Filter.Frequently,not_not] using H)
  obtain ⟨z,hz,hzx⟩:=mem_closure_iff_seq_limit.mp hb
  have H':∀ᶠk in atTop,ComplexRootMatching (d:=d) (P x) (P (z k)) ε:=
    complexRootRoster_eventually_close (P x) (P∘z) (hp x) (fun _=>hp _)
      (hd x) (fun _=>hd _) (fun j=>(hc j).continuousAt.tendsto.comp hzx)
      ε hε
  obtain ⟨k,hk⟩:=H'.exists
  exact hz k hk

theorem cadSpecializedComplexPolynomial_continuous_coeff {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D)(k:ℕ):
    Continuous fun x:Ambient n=>(cadSpecializedComplexPolynomial F i x).coeff k:=by
  simp only [cadSpecializedComplexPolynomial,parameterPolynomialSpecialize,Polynomial.coeff_map]
  exact Complex.continuous_ofReal.comp (saEval_continuous ((cadProjectedDerivative F i).coeff k))

/-- Exact projection sign-region hypotheses supply the nonzero and fixed-degree
conditions automatically, even on singular and nullifying lower strata. -/
theorem cadRootMatching_on_projection_region {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (i:CADDerivativeIndex s D)(x:C)
    (hi:parameterPolynomialSpecialize (cadProjectedDerivative F i) x.val≠0)
    (ε:ℝ)(hε:0<ε):
    ∀ᶠy:C in 𝓝 x,ComplexRootMatching
      (d:=(cadSpecializedComplexPolynomial F i x.val).natDegree)
      (cadSpecializedComplexPolynomial F i x.val)
      (cadSpecializedComplexPolynomial F i y.val) ε:=by
  apply complexRootMatching_local
  · intro y hy
    exact hi ((cadProjectedDerivative_degree_constancy F hF
      (hC x.val x.property y.val y.property) i).1.mpr
      ((cadSpecializedComplexPolynomial_zero_iff F i y.val).mp hy))
  · intro y
    rw [cadSpecializedComplexPolynomial_degree,cadSpecializedComplexPolynomial_degree]
    exact (cadProjectedDerivative_degree_constancy F hF
      (hC x.val x.property y.val y.property) i).2.symm
  · intro k
    exact (cadSpecializedComplexPolynomial_continuous_coeff F i k).comp continuous_subtype_val
  · exact hε

end
end R604
