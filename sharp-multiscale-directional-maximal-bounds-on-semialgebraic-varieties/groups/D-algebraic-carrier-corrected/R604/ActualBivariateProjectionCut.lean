module
public import R604.ActualBivariateResultant

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

/-- The Bézout identity before specialization handles even degree
drops, so every common real zero is on the resultant cut without
a leading-coefficient hypothesis. -/
theorem bivariateResultant_root_all {p q:RealBivariate}{t y:ℝ}
    (hDeg:p.natDegree≠0∨q.natDegree≠0)
    (hP:(bivariateAt p t).eval y=0)(hQ:(bivariateAt q t).eval y=0):
    (Polynomial.resultant p q).eval t=0:=by
  obtain ⟨a,b,_,_,H⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant
    (m:=p.natDegree) (n:=q.natDegree) p q le_rfl le_rfl hDeg
  have h:=congrArg (fun p:RealBivariate=>(bivariateAt p t).eval y) H
  unfold bivariateAt at h hP hQ
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.map_C,Polynomial.eval_C] at h
  rw [hP,hQ,zero_mul,zero_mul,zero_add] at h
  exact h.symm

/-- Exact projection of all common zeros of coprime fraction-field
polynomials into a finite real roster, including all specialized
degree drops. -/
theorem bivariate_projection_cut {p q:RealBivariate}{M:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q M)
    (hDeg:p.natDegree≠0∨q.natDegree≠0)
    (h: IsCoprime (p.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
      (q.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))):
    ∃E:Finset ℝ,E.card≤2*M^2∧∀t y:ℝ,(bivariateAt p t).eval y=0→(bivariateAt q t).eval y=0→t∈E:=by
  refine ⟨(Polynomial.resultant p q).roots.toFinset,?_ ,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (bivariateResultant_degree hp hq))
  · intro t y hx hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (bivariateResultant_ne_zero h)]
    exact bivariateResultant_root_all hDeg hx hy

end
end R604
