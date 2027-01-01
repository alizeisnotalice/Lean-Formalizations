module
public import R604.ActualBivariateCrosswalk

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def scalarGraphPoint (t y:ℝ):Ambient 2:=WithLp.toLp 2 (fun i=>if i=0 then t else y)

def scalarGraphOn (g:ℝ→ℝ)(S:Set ℝ):Set (Ambient 2):=
  {x| ∃t∈S,x=scalarGraphPoint t (g t)}

theorem scalarGraph_lastCoordinate (g:ℝ→ℝ)(S:Set ℝ):lastCoordinateGraph (n:=1) (scalarGraphOn g S):=by
  intro x hx y hy hXY
  obtain ⟨t,ht,rfl⟩:=hx
  obtain ⟨u,hu,rfl⟩:=hy
  have H:=hXY 0
  change t=u at H
  subst u
  rfl

/-- One-variable quantitative relative derivative Lemma 5.1 on a
differentiable scalar function with an actual semialgebraic graph.
No root relation, monotonicity or elimination premise remains in
this one-variable statement. The input graph may have arbitrary
Boolean formula and coefficients. -/
theorem actual_semialgebraic_scalar_logder {g:ℝ→ℝ}{l r:ℝ}{D:ℕ}
    (hS:SemialgebraicComplexity D (scalarGraphOn g (Ioo l r))):
    let M:=D^2
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)+
        (2*M)*(8*(3*M+1)^2+(M+1)*M+2*(M+1)^2)∧
      ∀a c:ℝ,a<c→Ioo a c⊆Ioo l r→(∀u∈Ioo a c,u∉T)→∀g':ℝ→ℝ,
      (∀u∈Ioo a c,HasDerivAt g (g' u) u)→
      (∀u∈Ioo a c,g u=0)∨
      ((∀u∈Ioo a c,g u≠0)∧∀t∈Ioo a c,|g' t/g t|≤20*((M:ℝ)+1)^4/markerDistance a c t):=by
  obtain ⟨p,hp,hD,hEq⟩:=actual_semialgebraic_graph_polynomial hS (scalarGraph_lastCoordinate g (Ioo l r))
  let q:=mvToBivariate p
  have hq:q≠0:=by intro h;exact hp (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hQ:bivariateDegreeLE q (D^2):=bivariateDegreeLE_mono (mvToBivariate_degree p) hD
  obtain ⟨T,hT,H⟩:=actual_algebraic_logder hq hQ
  refine ⟨T,hT,?_⟩
  intro a c hac hSub hNo g' hg
  apply H a c hac hNo g g' hg
  intro u hu
  have h := hEq (scalarGraphPoint u (g u)) ⟨u,hSub hu,rfl⟩
  rw [show q=mvToBivariate p from rfl,mvToBivariate_eval]
  exact h

end
end R604
