module
public import R604.ActualFiberGraphQueries

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadFixedBivariate {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n):RealBivariate:=
  mvToBivariate (saPolynomialSubst (scalarFiberPolynomials (m:=2) y) p)

theorem cadFixedBivariate_eval {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(t z:ℝ):
    bivariateEval (cadFixedBivariate p y) t z=saEval p (cadTuplePoint y ![t,z]):=by
  unfold cadFixedBivariate
  rw [mvToBivariate_eval]
  change saEval (saPolynomialSubst (scalarFiberPolynomials y) p) (scalarGraphPoint t z)=_
  rw [saPolynomialSubst_eval,scalarFiberPolynomials_map,cadTuplePoint_scalarGraph]

theorem cadFixedBivariate_at {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(t:ℝ):
    bivariateAt (cadFixedBivariate p y) t=parameterPolynomialSpecialize (splitLastPolynomial p) (concatAmbient y (scalarPoint t)):=by
  apply Polynomial.funext
  intro z
  change bivariateEval (cadFixedBivariate p y) t z=_
  rw [cadFixedBivariate_eval,splitLastPolynomial_eval,cadTuplePoint_scalarGraph,concatAmbient_assoc_last]
  congr 2
  ext i
  fin_cases i <;> rfl

theorem cadFixedBivariate_DY_eval {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(t z:ℝ):
    bivariateEval (bivariateDY (cadFixedBivariate p y)) t z=
    (parameterPolynomialSpecialize (splitLastPolynomial p) (concatAmbient y (scalarPoint t))).derivative.eval z:=by
  change ((bivariateDY (cadFixedBivariate p y)).map (Polynomial.evalRingHom t)).eval z=_
  unfold bivariateDY
  rw [←Polynomial.derivative_map]
  change (bivariateAt (cadFixedBivariate p y) t).derivative.eval z=_
  rw [cadFixedBivariate_at]

theorem cadFixedBivariate_degree {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D)(y:Ambient n):
    bivariateDegreeLE (cadFixedBivariate p y) D:=by
  unfold cadFixedBivariate
  apply bivariateDegreeLE_mono (mvToBivariate_degree _)
  exact (saPolynomialSubst_degree _ (scalarFiberPolynomials_degree y) p).trans (by simpa using hp)

/-- A continuous actual graph on an interval, with one nonzero simple
root equation of the actual parameter specialization, is analytic.
No analyticity of the graph is an input. -/
theorem actual_parameterized_simple_branch_analytic {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)
    (g:ℝ→ℝ){l r:ℝ}(hC:ContinuousOn g (Ioo l r))
    (hRoot:∀t∈Ioo l r,saEval p (cadTuplePoint y ![t,g t])=0)
    (hSimple:∀t∈Ioo l r,(parameterPolynomialSpecialize (splitLastPolynomial p) (concatAmbient y (scalarPoint t))).derivative.eval (g t)≠0):
    ∀t∈Ioo l r,AnalyticAt ℝ g t:=by
  intro t ht
  let P:=cadFixedBivariate p y
  have hR:bivariateEval P t (g t)=0:=(cadFixedBivariate_eval p y t _).trans (hRoot t ht)
  have hS:bivariateEval (bivariateDY P) t (g t)≠0:=by
    unfold P;rw [cadFixedBivariate_DY_eval];exact hSimple t ht
  obtain ⟨f,hF,hAn,hEq,hUnique⟩:=actual_analytic_simple_root P t (g t) hR hS
  have hCont:ContinuousAt (fun s:ℝ=>(s,g s)) t:=continuousAt_id.prodMk ((hC t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have H:∀ᶠs in 𝓝 t,bivariateEval P s (g s)=0→g s=f s:=hCont.tendsto.eventually hUnique
  have hE:g=ᶠ[𝓝 t]f:=by
    filter_upwards [H,Ioo_mem_nhds ht.1 ht.2] with s hs hI
    exact hs ((cadFixedBivariate_eval p y s _).trans (hRoot s hI))
  exact hAn.congr hE.symm

end
end R604
