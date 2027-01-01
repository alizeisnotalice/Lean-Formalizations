module
public import R604.ActualRootLogDerivative
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def univariateCutPolynomial (P:Finset (Polynomial ℝ)):Polynomial ℝ:=
  ∏p∈P.filter (fun p=>p≠0),p

theorem univariateCutPolynomial_ne_zero (P:Finset (Polynomial ℝ)):
    univariateCutPolynomial P≠0:=by
  classical
  unfold univariateCutPolynomial
  exact Finset.prod_ne_zero_iff.mpr (fun p hp=>(Finset.mem_filter.mp hp).2)

theorem univariateCutPolynomial_degree (P:Finset (Polynomial ℝ)) {D:ℕ}
    (hP:∀p∈P,p.natDegree≤D):
    (univariateCutPolynomial P).natDegree≤P.card*D:=by
  classical
  unfold univariateCutPolynomial
  calc
    _≤∑p∈P.filter (fun p=>p≠0),p.natDegree:=Polynomial.natDegree_prod_le _ _
    _≤∑_p∈P.filter (fun p=>p≠0),D:=Finset.sum_le_sum (fun p hp=>hP p (Finset.mem_filter.mp hp).1)
    _≤P.card*D:=by rw [Finset.sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- Exact union of all nonzero atom roots, with a polynomial-size
roster. This is valid for arbitrary real coefficients. -/
def univariateCutRoots (P:Finset (Polynomial ℝ)):Finset ℝ:=
  (univariateCutPolynomial P).roots.toFinset

theorem univariateCutRoots_iff (P:Finset (Polynomial ℝ)) (x:ℝ):
    x∈univariateCutRoots P↔∃p∈P,p≠0∧p.eval x=0:=by
  classical
  rw [univariateCutRoots,Multiset.mem_toFinset,Polynomial.mem_roots (univariateCutPolynomial_ne_zero P)]
  unfold Polynomial.IsRoot univariateCutPolynomial
  rw [eval_prod,Finset.prod_eq_zero_iff]
  simp [Finset.mem_filter,and_assoc]

theorem univariateCutRoots_card (P:Finset (Polynomial ℝ)) {D:ℕ}
    (hP:∀p∈P,p.natDegree≤D):
    (univariateCutRoots P).card≤P.card*D:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (univariateCutPolynomial_degree P hP))

theorem univariate_sign_constant (P:Finset (Polynomial ℝ)) {a b:ℝ} (hab:a≤b)
    (hNo:∀x∈Icc a b,x∉univariateCutRoots P) (p:Polynomial ℝ) (hp:p∈P):
    (p.eval a=0↔p.eval b=0)∧(0<p.eval a↔0<p.eval b):=by
  by_cases h:p=0
  · simp [h]
  have hn:∀x∈Icc a b,p.eval x≠0:=by
    intro x hx hzero
    exact hNo x hx ((univariateCutRoots_iff P x).mpr ⟨p,hp,h,hzero⟩)
  have hA:=hn a ⟨le_rfl,hab⟩
  have hB:=hn b ⟨hab,le_rfl⟩
  refine ⟨by simp [hA,hB],?_⟩
  constructor
  · intro hpos
    by_contra! hneg
    have hneg':p.eval b<0:=lt_of_le_of_ne hneg hB
    obtain ⟨c,hc,hzero⟩:=intermediate_value_Icc' hab (p.continuous.continuousOn) (show (0:ℝ)∈Icc (p.eval b) (p.eval a) from ⟨hneg'.le,hpos.le⟩)
    exact hn c hc hzero
  · intro hpos
    by_contra! hneg
    obtain ⟨c,hc,hzero⟩:=intermediate_value_Icc hab (p.continuous.continuousOn) (show (0:ℝ)∈Icc (p.eval a) (p.eval b) from ⟨hneg,hpos.le⟩)
    exact hn c hc hzero

end
end R604
