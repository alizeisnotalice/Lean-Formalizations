module
public import R604.ActualUniformBooleanCut

@[expose] public section
namespace R604
open Set Polynomial Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Every actual singleton ordinate of a Boolean semialgebraic graph
has an active nonzero specialized polynomial atom; the graph equation
cannot be supplied by an identically zero atom. -/
theorem actual_graph_active_atom {n:ℕ}(A:SAExpr (n+1))(y:Ambient n)(t:ℝ)
    (hT:A.holds (concatAmbient y (scalarPoint t)))
    (hSingle:∀s:ℝ,A.holds (concatAmbient y (scalarPoint s))→s=t):
    ∃p∈A.atoms,parameterPolynomialSpecialize (splitLastPolynomial p) y≠0∧
      (parameterPolynomialSpecialize (splitLastPolynomial p) y).eval t=0:=by
  let b:=trueFiberExpr A y
  have ht:b.holds (scalarPoint t):=(trueFiberExpr_evaluation A y t).mpr hT
  have hSing:b.denotation={scalarPoint t}:=by
    ext z
    constructor
    · intro hz
      have hz':b.holds (scalarPoint (z 0)):=by
        have he:scalarPoint (z 0)=z:=by ext i;fin_cases i;rfl
        rwa [he]
      have H:=hSingle (z 0) ((trueFiberExpr_evaluation A y _).mp hz')
      apply Set.mem_singleton_iff.mpr
      ext i
      fin_cases i
      exact H
    · intro hz
      obtain rfl:=Set.mem_singleton_iff.mp hz
      exact ht
  have hNo:scalarPoint t∉interior b.denotation:=by rw [hSing,interior_singleton];simp
  have h0:=b.cutPolynomial_boundary (scalarPoint t) ht hNo
  unfold SAExpr.cutPolynomial saEval at h0
  rw [map_prod] at h0
  obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp h0
  obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
  change r∈(A.subst (scalarFiberPolynomials (m:=1) y)).atoms at hrA
  rw [SAExpr.atoms_subst_actual] at hrA
  obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
  have hP:=splitLastPolynomial_specialization p y
  have hpNZ:parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
    rw [hP];exact mvToUnivariate_ne_zero hrNZ
  refine ⟨p,hpa,hpNZ,?_⟩
  rw [hP,mvToUnivariate_eval]
  exact hrz

def cadGraphAtomDerivative {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(j:Fin (D+1)):MvPolynomial (Fin (n+1)) ℝ:=
  cadDerivativeAtomPolynomial (D:=D) (fun _:Fin 1=>p) (0,j)

theorem cadGraphAtomDerivative_degree {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hp:p.totalDegree≤D)(j:Fin (D+1)):
    (cadGraphAtomDerivative p j).totalDegree≤2*D:=cadDerivativeAtomPolynomial_degree _ (fun _=>hp) _

theorem cadGraphAtomDerivative_specialize {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hp:p.totalDegree≤D)(j:Fin (D+1))(y:Ambient n):
    parameterPolynomialSpecialize (splitLastPolynomial (cadGraphAtomDerivative p j)) y=
      (Polynomial.derivative^[j.val]) (parameterPolynomialSpecialize (splitLastPolynomial p) y):=by
  unfold cadGraphAtomDerivative
  rw [cadDerivativeAtomPolynomial_specialize _ (fun _=>hp),cadSpecializedRealPolynomial_iterated_derivative]

theorem actual_graph_simple_atom {n D:ℕ}(A:SAExpr (n+1))(hD:A.degree≤D)(y:Ambient n)(t:ℝ)
    (hT:A.holds (concatAmbient y (scalarPoint t)))
    (hSingle:∀s:ℝ,A.holds (concatAmbient y (scalarPoint s))→s=t):
    ∃p∈A.atoms,∃j:Fin (D+1),
      saEval (cadGraphAtomDerivative p j) (concatAmbient y (scalarPoint t))=0∧
      (parameterPolynomialSpecialize (splitLastPolynomial (cadGraphAtomDerivative p j)) y).derivative.eval t≠0:=by
  obtain ⟨p,hp,hNZ,h0⟩:=actual_graph_active_atom A y t hT hSingle
  have hpD: p.totalDegree≤D:=(A.atoms_degree p hp).trans hD
  obtain ⟨j,hj,hEq,hSimple⟩:=polynomial_simpleIteratedRoot _ hNZ t h0
  have hJ:j<D+1:=by
    have HD:(parameterPolynomialSpecialize (splitLastPolynomial p) y).natDegree≤D:=
      Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree p).trans hpD)
    omega
  refine ⟨p,hp,⟨j,hJ⟩,?_,?_⟩
  · rw [←splitLastPolynomial_eval,cadGraphAtomDerivative_specialize p hpD]
    exact hEq
  · rw [cadGraphAtomDerivative_specialize p hpD]
    exact hSimple

end
end R604
