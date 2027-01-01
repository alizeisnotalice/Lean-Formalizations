module
public import R604.ActualUnivariateSignCells

@[expose] public section
namespace R604
open Set
noncomputable section

def polynomialPullback {n:ℕ} (g:Fin n→Polynomial ℝ) :=
  MvPolynomial.eval₂Hom Polynomial.C g

def polynomialPath {n:ℕ} (g:Fin n→Polynomial ℝ) (t:ℝ):Ambient n:=
  WithLp.toLp 2 (fun i=>(g i).eval t)

theorem polynomialPullback_eval {n:ℕ} (g:Fin n→Polynomial ℝ)
    (p:MvPolynomial (Fin n) ℝ) (t:ℝ):
    (polynomialPullback g p).eval t=MvPolynomial.eval (fun i=>polynomialPath g t i) p:=by
  unfold polynomialPullback
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C g p)=_
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext x
  · simp
  · rw [MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
    rfl

theorem polynomialPullback_degree {n:ℕ} (g:Fin n→Polynomial ℝ) {L:ℕ}
    (hg:∀i,(g i).natDegree≤L) (p:MvPolynomial (Fin n) ℝ):
    (polynomialPullback g p).natDegree≤p.totalDegree*L:=by
  unfold polynomialPullback
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂Hom_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  unfold Finsupp.prod
  calc
    _≤∑i∈s.support, (g i^s i).natDegree:=Polynomial.natDegree_prod_le _ _
    _≤∑i∈s.support,s i*L:=Finset.sum_le_sum (fun i hi=>
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hg i)))
    _=(s.sum fun _ e=>e)*L:=by rw [Finsupp.sum,Finset.sum_mul]
    _≤p.totalDegree*L:=Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

def SAExpr.polynomialAtoms {n:ℕ} (g:Fin n→Polynomial ℝ):SAExpr n→Finset (Polynomial ℝ)
  | .truth|.falsity=>∅
  | .eqZero p|.gtZero p=>{polynomialPullback g p}
  | .conj a b|.disj a b=>a.polynomialAtoms g ∪ b.polynomialAtoms g
  | .neg a=>a.polynomialAtoms g

theorem SAExpr.polynomialAtoms_card {n:ℕ} (g:Fin n→Polynomial ℝ) (a:SAExpr n):
    (a.polynomialAtoms g).card≤a.size:=by
  induction a <;> simp only [SAExpr.polynomialAtoms,SAExpr.size,Finset.card_empty,Finset.card_singleton]
  all_goals first | omega | apply (Finset.card_union_le _ _).trans;omega

theorem SAExpr.polynomialAtoms_degree {n:ℕ} (g:Fin n→Polynomial ℝ) {L:ℕ}
    (hg:∀i,(g i).natDegree≤L) (a:SAExpr n):
    ∀p∈a.polynomialAtoms g,p.natDegree≤a.degree*L:=by
  induction a with
  | truth|falsity=>simp [SAExpr.polynomialAtoms]
  | eqZero P|gtZero P=>
    intro p hp
    rw [SAExpr.polynomialAtoms,Finset.mem_singleton] at hp
    subst p
    exact polynomialPullback_degree g hg P
  | neg a ih=> exact ih
  | conj a b ia ib|disj a b ia ib=>
    intro p hp
    have H:p∈a.polynomialAtoms g∨p∈b.polynomialAtoms g:=Finset.mem_union.mp hp
    rcases H with h|h
    · exact (ia p h).trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    · exact (ib p h).trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

theorem SAExpr.polynomialPath_sign {n:ℕ} (g:Fin n→Polynomial ℝ)
    (a:SAExpr n) {u v:ℝ} (huv:u≤v)
    (hNo:∀t∈Icc u v,t∉univariateCutRoots (a.polynomialAtoms g)):
    a.holds (polynomialPath g u)↔a.holds (polynomialPath g v):=by
  have hMono:∀{P Q:Finset (Polynomial ℝ)},P⊆Q→univariateCutRoots P⊆univariateCutRoots Q:=by
    intro P Q h x hx
    obtain ⟨p,hp,hne,hzero⟩:=(univariateCutRoots_iff P x).mp hx
    exact (univariateCutRoots_iff Q x).mpr ⟨p,h hp,hne,hzero⟩
  induction a with
  | truth|falsity=>simp [SAExpr.holds]
  | eqZero p=>
    simp only [SAExpr.holds,←polynomialPullback_eval]
    exact (univariate_sign_constant _ huv hNo _ (Finset.mem_singleton_self _)).1
  | gtZero p=>
    simp only [SAExpr.holds,←polynomialPullback_eval]
    exact (univariate_sign_constant _ huv hNo _ (Finset.mem_singleton_self _)).2
  | neg a ih=>exact not_congr (ih hNo)
  | conj a b ia ib|disj a b ia ib=>
    have ha:∀t∈Icc u v,t∉univariateCutRoots (a.polynomialAtoms g):=
      fun t ht h=>hNo t ht (hMono Finset.subset_union_left h)
    have hb:∀t∈Icc u v,t∉univariateCutRoots (b.polynomialAtoms g):=
      fun t ht h=>hNo t ht (hMono Finset.subset_union_right h)
    simp only [SAExpr.holds,ia ha,ib hb]

/-- Literal polynomial-path sign changes are controlled by at most
size × degree × path-degree real cut points, even for formulae with
multiple Boolean occurrences, zero polynomials and all real coefficients. -/
theorem actual_semialgebraic_polynomial_path {n:ℕ} (g:Fin n→Polynomial ℝ)
    {L:ℕ} (hg:∀i,(g i).natDegree≤L) (a:SAExpr n):
    ∃T:Finset ℝ,T.card≤a.size*a.degree*L ∧
      ∀u v:ℝ,u≤v→(∀t∈Icc u v,t∉T)→
      (a.holds (polynomialPath g u)↔a.holds (polynomialPath g v)):=by
  refine ⟨univariateCutRoots (a.polynomialAtoms g),?_,fun u v h hNo=>a.polynomialPath_sign g h hNo⟩
  calc
    _≤(a.polynomialAtoms g).card*(a.degree*L):=univariateCutRoots_card _ (a.polynomialAtoms_degree g hg)
    _≤a.size*a.degree*L:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_right _ (a.polynomialAtoms_card g)

end
end R604
