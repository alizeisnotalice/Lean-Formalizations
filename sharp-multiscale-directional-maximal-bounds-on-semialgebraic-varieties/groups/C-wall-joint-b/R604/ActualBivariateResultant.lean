module
public import R604.ActualSAGraphPolynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

abbrev RealBivariate:=Polynomial (Polynomial ℝ)

def bivariateDegreeLE (p:RealBivariate)(M:ℕ):Prop:=
    p.natDegree≤M ∧ ∀i,(p.coeff i).natDegree≤M

def bivariateAt (p:RealBivariate)(t:ℝ):Polynomial ℝ:=
    p.map (Polynomial.evalRingHom t)

theorem bivariateSylvester_degree {p q:RealBivariate}{M m n:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q M)
    (i j:Fin (m+n)):
    (Polynomial.sylvester p q m n i j).natDegree≤M:=by
  induction j using Fin.addCases <;> simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
   split_ifs <;> first | exact hp.2 _ | exact hq.2 _ | simp

/-- Sylvester determinant gives an exact polynomial projection cut,
with quadratic degree in the common bivariate degree budget. -/
theorem bivariateResultant_degree {p q:RealBivariate}{M:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q M):
    (Polynomial.resultant p q).natDegree≤2*M^2:=by
  let m:=p.natDegree
  let n:=q.natDegree
  unfold Polynomial.resultant
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ hσ
  have H:((∏i:Fin (m+n),Polynomial.sylvester p q m n (σ i) i):Polynomial ℝ).natDegree≤(m+n)*M:=by
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply (Finset.sum_le_sum fun i _=>bivariateSylvester_degree hp hq (σ i) i).trans
    simp [m,n]
  apply Polynomial.natDegree_mul_le.trans
  have hSign:(↑(Equiv.Perm.sign σ):Polynomial ℝ).natDegree=0:=by simp
  rw [hSign,zero_add]
  exact H.trans (by dsimp [m,n];nlinarith [hp.1,hq.1])

theorem bivariateAt_degree {p:RealBivariate}{t:ℝ}
    (hLead:p.leadingCoeff.eval t≠0):(bivariateAt p t).natDegree=p.natDegree:=by
  exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom t) hLead

theorem bivariateResultant_ne_zero {p q:RealBivariate}
    (h: IsCoprime (p.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      (q.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))):
    Polynomial.resultant p q≠0:=by
  let φ:=algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hInject:Function.Injective φ:=IsFractionRing.injective _ _
  have hp: (p.map φ).natDegree=p.natDegree:=Polynomial.natDegree_map_eq_of_injective hInject _
  have hq: (q.map φ).natDegree=q.natDegree:=Polynomial.natDegree_map_eq_of_injective hInject _
  intro hz
  have H:=congrArg φ hz
  rw [←Polynomial.resultant_map_map,←hp,←hq,map_zero] at H
  have H' := (Polynomial.resultant_eq_zero_iff.mp H).2
  exact H' h

/-- Every common root where the leading coefficients remain
nonzero is contained in the true resultant zero set. -/
theorem bivariateResultant_root {p q:RealBivariate}{t y:ℝ}
    (hp:p.leadingCoeff.eval t≠0)(hq:q.leadingCoeff.eval t≠0)
    (hP:(bivariateAt p t).eval y=0)(hQ:(bivariateAt q t).eval y=0):
    (Polynomial.resultant p q).eval t=0:=by
  have h₁:=bivariateAt_degree hp
  have h₂:=bivariateAt_degree hq
  change Polynomial.evalRingHom t (Polynomial.resultant p q)=0
  rw [←Polynomial.resultant_map_map,←h₁,←h₂]
  apply Polynomial.resultant_eq_zero_iff.mpr
  have hp0:bivariateAt p t≠0:=by
    intro h
    have H:(bivariateAt p t).coeff p.natDegree=p.leadingCoeff.eval t:=by
      rw [bivariateAt,Polynomial.coeff_map,Polynomial.coeff_natDegree];rfl
    rw [h,Polynomial.coeff_zero] at H
    exact hp H.symm
  refine ⟨Or.inl hp0,?_⟩
  rintro ⟨a,b,H⟩
  have H':=congrArg (Polynomial.eval y) H
  change (a*(bivariateAt p t)+b*(bivariateAt q t)).eval y=(1:Polynomial ℝ).eval y at H'
  simp [hP,hQ] at H'

theorem bivariateResultant_root_count {p q:RealBivariate}{M:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q M)
    (h: IsCoprime (p.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      (q.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))):
    ∃E:Finset ℝ,E.card≤2*M^2∧∀t y:ℝ,p.leadingCoeff.eval t≠0→q.leadingCoeff.eval t≠0→
      (bivariateAt p t).eval y=0→(bivariateAt q t).eval y=0→t∈E:=by
  refine ⟨(Polynomial.resultant p q).roots.toFinset,?_ ,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (bivariateResultant_degree hp hq))
  · intro t y hP hQ hx hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (bivariateResultant_ne_zero h)]
    exact bivariateResultant_root hP hQ hx hy

end
end R604
