module
public import R604.ActualSemialgebraicScalarLogder

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def saPolynomialMap {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ):Ambient m→Ambient n:=
  fun x=>WithLp.toLp 2 (fun i=>saEval (F i) x)

def saPolynomialSubst {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ):MvPolynomial (Fin n) ℝ→+*MvPolynomial (Fin m) ℝ:=
  MvPolynomial.eval₂Hom MvPolynomial.C F

theorem saPolynomialSubst_eval {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)
    (p:MvPolynomial (Fin n) ℝ)(x:Ambient m):
    saEval (saPolynomialSubst F p) x=saEval p (saPolynomialMap F x):=by
  unfold saEval saPolynomialSubst saPolynomialMap
  change MvPolynomial.eval _ (MvPolynomial.eval₂Hom MvPolynomial.C F p)=_
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext y
  · simp
  · simp [saEval]

theorem saPolynomialSubst_degree {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)
    {L:ℕ}(hF:∀i,(F i).totalDegree≤L)(p:MvPolynomial (Fin n) ℝ):
    (saPolynomialSubst F p).totalDegree≤p.totalDegree*L:=by
  unfold saPolynomialSubst
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.eval₂Hom_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  unfold Finsupp.prod
  calc
    _≤∑i∈s.support,(F i^s i).totalDegree:=MvPolynomial.totalDegree_finsetProd _ _
    _≤∑i∈s.support,s i*L:=Finset.sum_le_sum (fun i hi=>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hF i)))
    _=(s.sum fun _ j=>j)*L:=by rw [Finsupp.sum,Finset.sum_mul]
    _≤p.totalDegree*L:=Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

def SAExpr.subst {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ):SAExpr n→SAExpr m
  | .truth=>.truth
  | .falsity=>.falsity
  | .eqZero p=>.eqZero (saPolynomialSubst F p)
  | .gtZero p=>.gtZero (saPolynomialSubst F p)
  | .conj a b=>.conj (a.subst F) (b.subst F)
  | .disj a b=>.disj (a.subst F) (b.subst F)
  | .neg a=>.neg (a.subst F)

theorem SAExpr.subst_size {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)(a:SAExpr n):
    (a.subst F).size=a.size:=by induction a <;> simp_all [SAExpr.subst,SAExpr.size]

theorem SAExpr.subst_degree {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)
    {L:ℕ}(hF:∀i,(F i).totalDegree≤L)(a:SAExpr n):
    (a.subst F).degree≤a.degree*L:=by
  induction a with
  | truth|falsity=>simp [SAExpr.subst,SAExpr.degree]
  | eqZero p|gtZero p=>exact saPolynomialSubst_degree F hF p
  | neg a ih=>exact ih
  | conj a b ih₁ ih₂|disj a b ih₁ ih₂=>
    simp only [SAExpr.subst,SAExpr.degree,max_le_iff]
    exact ⟨ih₁.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
      ih₂.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

theorem SAExpr.subst_holds {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)(a:SAExpr n)(x:Ambient m):
    (a.subst F).holds x↔a.holds (saPolynomialMap F x):=by
  induction a with
  | truth|falsity=>simp [SAExpr.subst,SAExpr.holds]
  | eqZero p=>
    change saEval (saPolynomialSubst F p) x=0↔saEval p (saPolynomialMap F x)=0
    rw [saPolynomialSubst_eval]
  | gtZero p=>
    change 0<saEval (saPolynomialSubst F p) x↔0<saEval p (saPolynomialMap F x)
    rw [saPolynomialSubst_eval]
  | neg a ih=>exact not_congr ih
  | conj a b ia ib|disj a b ia ib=>simp only [SAExpr.subst,SAExpr.holds,ia,ib]

/-- Polynomial pullbacks preserve the actual SA syntax and exact
description bound uniformly in every real coefficient. -/
theorem semialgebraic_polynomial_preimage {n m D L:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ)
    (hF:∀i,(F i).totalDegree≤L){S:Set (Ambient n)}(hS:SemialgebraicComplexity D S):
    SemialgebraicComplexity (max D (D*L)) (saPolynomialMap F ⁻¹' S):=by
  obtain ⟨a,hSize,hDegree,rfl⟩:=hS
  refine ⟨a.subst F,?_,?_,?_⟩
  · rw [SAExpr.subst_size];exact hSize.trans (le_max_left _ _)
  · exact (a.subst_degree F hF).trans ((Nat.mul_le_mul_right _ hDegree).trans (le_max_right _ _))
  · ext x;exact a.subst_holds F x

theorem semialgebraic_inter {n D E:ℕ}{S T:Set (Ambient n)}
    (hS:SemialgebraicComplexity D S)(hT:SemialgebraicComplexity E T):
    SemialgebraicComplexity (D+E+1) (S∩T):=by
  obtain ⟨a,ha,hDa,rfl⟩:=hS
  obtain ⟨b,hb,hDb,rfl⟩:=hT
  refine ⟨.conj a b,?_,?_,rfl⟩
  · simp only [SAExpr.size];omega
  · simp only [SAExpr.degree];omega

end
end R604
