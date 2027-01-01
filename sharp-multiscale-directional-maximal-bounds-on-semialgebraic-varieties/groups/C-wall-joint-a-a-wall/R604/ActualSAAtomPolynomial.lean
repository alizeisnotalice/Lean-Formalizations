module
public import R604.PublicPaperVocabulary
public import R604.ActualFarMarkerFinal
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def SAExpr.atoms {n:ℕ}:SAExpr n→Finset (MvPolynomial (Fin n) ℝ)
  | .truth|.falsity=>∅
  | .eqZero p|.gtZero p=>{p}
  | .conj a b|.disj a b=>a.atoms∪b.atoms
  | .neg a=>a.atoms

theorem SAExpr.atoms_card {n:ℕ}(a:SAExpr n):a.atoms.card≤a.size:=by
  induction a <;> simp only [SAExpr.atoms,SAExpr.size,Finset.card_empty,Finset.card_singleton]
  all_goals first | omega | apply (Finset.card_union_le _ _).trans;omega

theorem SAExpr.atoms_degree {n:ℕ}(a:SAExpr n):∀p∈a.atoms,p.totalDegree≤a.degree:=by
  induction a with
  | truth|falsity=>simp [SAExpr.atoms]
  | eqZero p|gtZero p=>simp [SAExpr.atoms,SAExpr.degree]
  | neg a ih=>exact ih
  | conj a b ia ib|disj a b ia ib=>
    intro p hp
    rcases Finset.mem_union.mp hp with ha|hb
    · exact (ia p ha).trans (Nat.le_max_left _ _)
    · exact (ib p hb).trans (Nat.le_max_right _ _)

-- Source declaration relocated unchanged to PublicPaperVocabulary: saEval

theorem saEval_continuous {n:ℕ}(p:MvPolynomial (Fin n) ℝ):Continuous (saEval p):=by
  unfold saEval
  exact (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n=>ℝ))

theorem SAExpr.eventually_same_of_nonzero {n:ℕ}(a:SAExpr n)(x:Ambient n)
    (h:∀p∈a.atoms,p≠0→saEval p x≠0):
    ∀ᶠ y in 𝓝 x,a.holds y↔a.holds x:=by
  induction a with
  | truth|falsity=>simp [SAExpr.holds]
  | eqZero p =>
    by_cases hz:p=0
    · simp [hz,SAExpr.holds]
    · have hp:=h p (Finset.mem_singleton_self _) hz
      have hE:∀ᶠ y in 𝓝 x,saEval p y≠0:=(saEval_continuous p).continuousAt.eventually_ne hp
      filter_upwards [hE] with y hy
      simpa [SAExpr.holds,saEval] using iff_of_false hy hp
  | gtZero p=>
    by_cases hz:p=0
    · simp [hz,SAExpr.holds]
    · have hp:=h p (Finset.mem_singleton_self _) hz
      rcases lt_or_gt_of_ne hp with hn|hn
      · have hN:∀ᶠ y in 𝓝 x,saEval p y<0:=(saEval_continuous p).continuousAt.eventually_lt continuousAt_const hn
        filter_upwards [hN] with y hy
        simpa [SAExpr.holds,saEval] using iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hn.le)
      · have hP:∀ᶠ y in 𝓝 x,0<saEval p y:=continuousAt_const.eventually_lt (saEval_continuous p).continuousAt hn
        filter_upwards [hP] with y hy
        simpa [SAExpr.holds,saEval] using iff_of_true hy hn
  | neg a ih=>
    exact (ih h).mono (fun _ h=>not_congr h)
  | conj a b ia ib|disj a b ia ib=>
    have ha:=ia (fun p hp=>h p (Finset.mem_union_left _ hp))
    have hb:=ib (fun p hp=>h p (Finset.mem_union_right _ hp))
    filter_upwards [ha,hb] with y ha hb
    simp only [SAExpr.holds,ha,hb]

def SAExpr.cutPolynomial {n:ℕ}(a:SAExpr n):MvPolynomial (Fin n) ℝ:=
    ∏p∈a.atoms.filter (fun p=>p≠0),p

theorem SAExpr.cutPolynomial_ne_zero {n:ℕ}(a:SAExpr n):a.cutPolynomial≠0:=by
  unfold SAExpr.cutPolynomial
  exact Finset.prod_ne_zero_iff.mpr (fun p hp=>(Finset.mem_filter.mp hp).2)

theorem SAExpr.cutPolynomial_degree {n:ℕ}(a:SAExpr n):a.cutPolynomial.totalDegree≤a.size*a.degree:=by
  classical
  have H:∀E:Finset (MvPolynomial (Fin n) ℝ),
    (∏p∈E,p).totalDegree≤∑p∈E,p.totalDegree:=by
    intro E
    induction E using Finset.induction_on with
    | empty=>simp
    | insert p E hp ih=>simp only [Finset.prod_insert hp,Finset.sum_insert hp];exact (MvPolynomial.totalDegree_mul p _).trans (Nat.add_le_add le_rfl ih)
  unfold SAExpr.cutPolynomial
  calc
    _≤∑p∈a.atoms.filter (fun p=>p≠0),p.totalDegree:=H _
    _≤∑p∈a.atoms.filter (fun p=>p≠0),a.degree:=Finset.sum_le_sum (fun p hp=>a.atoms_degree _ (Finset.mem_filter.mp hp).1)
    _≤a.size*a.degree:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans a.atoms_card)

/-- Every point of a quantifier-free semialgebraic set that is not
in its interior lies on a genuine nonzero polynomial of degree
at most the square of its description complexity. -/
theorem SAExpr.cutPolynomial_boundary {n:ℕ}(a:SAExpr n)(x:Ambient n)
    (hx:x∈a.denotation)(hNo:x∉interior a.denotation):
    saEval a.cutPolynomial x=0:=by
  by_contra! h
  have hp:∀p∈a.atoms,p≠0→saEval p x≠0:=by
    intro p hp hne hp0
    apply h
    unfold saEval SAExpr.cutPolynomial
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp,hne⟩) hp0
  apply hNo
  rw [mem_interior_iff_mem_nhds]
  exact (a.eventually_same_of_nonzero x hp).mono (fun y h=>h.mpr hx)

/-- Polynomial enclosure is obtained from the actual SA syntax,
without a CAD/QE or dimension oracle. -/
theorem actual_semialgebraic_emptyInterior_polynomial {n D:ℕ}{S:Set (Ambient n)}
    (hS:SemialgebraicComplexity D S)(hEmpty:interior S=∅):
    ∃p:MvPolynomial (Fin n) ℝ,p≠0∧p.totalDegree≤D^2∧∀x∈S,saEval p x=0:=by
  obtain ⟨a,hSize,hDegree,rfl⟩:=hS
  refine ⟨a.cutPolynomial,a.cutPolynomial_ne_zero,a.cutPolynomial_degree.trans ?_,
    fun x hx=>a.cutPolynomial_boundary x hx (by rw [hEmpty];simp)⟩
  rw [pow_two]
  exact Nat.mul_le_mul hSize hDegree

end
end R604
